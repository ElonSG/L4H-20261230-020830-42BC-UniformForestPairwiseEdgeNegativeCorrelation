use std::collections::BTreeMap;
use std::ops::{Add, Mul, Sub};

const ATTACHMENTS: [(usize, usize); 9] = [
    (0, 4),
    (1, 4),
    (2, 4),
    (3, 4),
    (0, 5),
    (1, 5),
    (2, 5),
    (3, 5),
    (4, 5),
];

#[derive(Clone)]
struct Components([usize; 6]);

impl Components {
    fn add(&mut self, (a, b): (usize, usize)) -> bool {
        let from = self.0[b];
        let to = self.0[a];
        if to == from {
            return false;
        }
        for part in &mut self.0 {
            if *part == from {
                *part = to;
            }
        }
        true
    }
}

const PAIRS: [(usize, usize); 4] = [(0, 2), (0, 3), (1, 2), (1, 3)];

fn partition_code(components: &[usize]) -> usize {
    let mut next = 0;
    let mut canonical = [usize::MAX; 6];
    let mut code = 0;
    for (i, &root) in components[..4].iter().enumerate() {
        if canonical[root] == usize::MAX {
            canonical[root] = next;
            next += 1;
        }
        code |= canonical[root] << (2 * i);
    }
    code
}

fn join(left: usize, right: usize) -> usize {
    let mut part = Components(std::array::from_fn(|v| v));
    for i in 0..4 {
        for j in 0..i {
            if (left >> (2 * i)) & 3 == (left >> (2 * j)) & 3
                || (right >> (2 * i)) & 3 == (right >> (2 * j)) & 3
            {
                part.add((i, j));
            }
        }
    }
    partition_code(&part.0)
}

fn rank(code: usize) -> usize {
    3 - (0..4).map(|i| (code >> (2 * i)) & 3).max().unwrap()
}

fn partition_where(edges: &[(usize, usize)]) -> usize {
    let mut part = Components(std::array::from_fn(|v| v));
    for &edge in edges {
        part.add(edge);
    }
    partition_code(&part.0)
}

struct Basis {
    kinds: Vec<usize>,
    products: Vec<(usize, usize, usize)>,
    rows: Vec<(usize, usize)>,
    apart: usize,
}

impl Basis {
    fn new() -> Self {
        let mut kinds: Vec<_> = (0..256)
            .filter(|&n| {
                let labels: [usize; 6] = std::array::from_fn(|i| (n >> (2 * (i % 4))) & 3);
                partition_code(&labels) == n
            })
            .collect();
        kinds.sort_by_key(|&code| (rank(code), code));
        assert_eq!(kinds.len(), 15);
        let apart = kinds[0];
        let mut products = Vec::new();
        for &a in &kinds[1..] {
            for &b in &kinds[1..] {
                let c = join(a, b);
                if rank(c) == rank(a) + rank(b) {
                    products.push((a, b, c));
                }
            }
        }
        let rows = (0..1 << ATTACHMENTS.len())
            .filter_map(|mask| {
                let mut parts = Components(std::array::from_fn(|v| v));
                let acyclic = ATTACHMENTS
                    .iter()
                    .enumerate()
                    .all(|(i, &edge)| mask & (1 << i) == 0 || parts.add(edge));
                acyclic.then(|| (mask, partition_code(&parts.0)))
            })
            .collect();
        Self {
            kinds,
            products,
            rows,
            apart,
        }
    }
}

type Exponents = [u8; 7];
const CONSTANT: Exponents = [0; 7];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Poly(BTreeMap<Exponents, i128>);

impl Poly {
    fn mono(key: Exponents, c: i128) -> Self {
        let mut p = Self::default();
        if c != 0 {
            p.0.insert(key, c);
        }
        p
    }
    fn var(i: usize) -> Self {
        let mut exponent = CONSTANT;
        exponent[i] = 1;
        Self::mono(exponent, 1)
    }
    fn square(&self) -> Self {
        self * self
    }
    fn times(&self, scalar: i128) -> Self {
        let mut out = Self::default();
        out.add_scaled(self, scalar);
        out
    }
    fn add_scaled(&mut self, other: &Self, scalar: i128) {
        for (&m, &c) in &other.0 {
            let next = self.0.entry(m).or_default();
            *next += scalar * c;
            if *next == 0 {
                self.0.remove(&m);
            }
        }
    }
    fn at(&self, values: [i128; 7]) -> i128 {
        self.0
            .iter()
            .map(|(&key, &c)| {
                c * values
                    .iter()
                    .enumerate()
                    .map(|(i, v)| v.pow(u32::from(key[i])))
                    .product::<i128>()
            })
            .sum()
    }
    fn check_nonnegative(&self, label: &str) {
        let neg = self.0.values().filter(|&&v| v < 0).count();
        println!(
            "{label}: {} nonzero coefficients, {neg} negative",
            self.0.len()
        );
        assert_eq!(neg, 0, "{label}");
    }
}
impl Add for &Poly {
    type Output = Poly;
    fn add(self, rhs: Self) -> Poly {
        let mut out = self.clone();
        out.add_scaled(rhs, 1);
        out
    }
}
impl Sub for &Poly {
    type Output = Poly;
    fn sub(self, rhs: Self) -> Poly {
        let mut out = self.clone();
        out.add_scaled(rhs, -1);
        out
    }
}
impl Mul for &Poly {
    type Output = Poly;
    fn mul(self, rhs: Self) -> Poly {
        let mut out = Poly::default();
        for (&k, &a) in &self.0 {
            for (&l, &b) in &rhs.0 {
                let exponent = std::array::from_fn(|i| k[i] + l[i]);
                *out.0.entry(exponent).or_default() += a * b;
            }
        }
        out.0.retain(|_, c| *c != 0);
        out
    }
}

fn symbolic(basis: &Basis, weights: &[Poly; 9]) -> ([Poly; 256], [Poly; 256], [Poly; 256]) {
    let mut masses: [Poly; 256] = std::array::from_fn(|_| Poly::default());
    for &(mask, part) in &basis.rows {
        let mut term = Poly::mono(CONSTANT, 1);
        for (i, weight) in weights.iter().enumerate() {
            if mask & (1 << i) != 0 {
                term = &term * weight;
            }
        }
        masses[part].add_scaled(&term, 1);
    }
    let mut square: [Poly; 256] = std::array::from_fn(|_| Poly::default());
    let mut cube: [Poly; 256] = std::array::from_fn(|_| Poly::default());
    for &(a, b, c) in &basis.products {
        square[c].add_scaled(&(&masses[a] * &masses[b]), 1);
    }
    for &(a, b, c) in &basis.products {
        cube[c].add_scaled(&(&square[a] * &masses[b]), 1);
    }
    (masses, square, cube)
}

struct Coordinates {
    apart: Poly,
    cross: [Poly; 4],
    triple_adjusted: [Poly; 4],
    pairing_total: Poly,
    pairing_imbalance: Poly,
    full_adjusted: Poly,
}

fn coordinates(basis: &Basis, weights: &[Poly; 9]) -> Coordinates {
    let (p, square, cube) = symbolic(basis, weights);
    let apart = &p[basis.apart];
    assert_eq!(apart.0.get(&CONSTANT), Some(&1));
    let cross = PAIRS.map(|pair| p[partition_where(&[pair])].clone());
    let [p0, pp, pm] =
        [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]].map(|e| partition_where(&e));
    // Rank-two logarithm numerators have denominator 2 D^2.
    let log_rank_two = |key: usize| &(apart * &p[key]).times(2) - &square[key];
    let l0 = log_rank_two(p0);
    let lp = log_rank_two(pp);
    let lm = log_rank_two(pm);
    let imbalance = &lp - &lm;
    let total = &(&lp + &lm) - &l0.times(2);
    let triple_adjusted = std::array::from_fn(|i| {
        let v: Vec<_> = (0..4).filter(|j| *j != i).collect();
        let key = partition_where(&[(v[0], v[1]), (v[0], v[2])]);
        // G has denominator 4 D^2.
        &log_rank_two(key).times(2) + &(&lp + &lm)
    });
    let full = *basis.kinds.last().unwrap();
    let k = &(&(&(&apart.square() * &p[full]).times(6) - &(apart * &square[full]).times(3))
        + &cube[full].times(2))
        + &(apart * &(&(&l0 - &lp) - &lm)).times(3);
    Coordinates {
        apart: apart.clone(),
        cross,
        triple_adjusted,
        pairing_total: total,
        pairing_imbalance: imbalance,
        full_adjusted: k,
    }
}

impl Coordinates {
    fn common(&self) -> (Poly, Poly, Poly) {
        let [q0, q1, q2, q3] = &self.cross;
        let [g0, g1, g2, g3] = &self.triple_adjusted;
        let mass = &(q0 + q1) + &(q2 + q3);
        let midpoint =
            &(&(&mass * &self.apart) - &(&(g0 + g1) + &(g2 + g3))) + &self.pairing_total.times(4);
        let loss =
            &(&mass * &self.full_adjusted).times(2) + &self.pairing_imbalance.square().times(3);
        (mass, midpoint, loss)
    }
}

fn check_mirror(local: &Coordinates) {
    let apart = &local.apart;
    let [q0, q1, q2, q3] = &local.cross;
    let [g0, g1, g2, g3] = &local.triple_adjusted;
    assert_eq!(q0, q3);
    assert_eq!(q1, q2);
    assert_eq!(g0, g1);
    assert_eq!(g2, g3);
    let (mass, midpoint, loss) = local.common();
    let md = &mass * apart;
    let vx = &md - &(g2 + g3);
    let vy = &md - &(g0 + g1);
    let constant = &(&(&mass * &vx) * &vy).times(3)
        + &(&(apart + &mass) * &(&(&mass.square() * &midpoint).times(3) - &loss.times(4)));
    let linear = &(&(&mass * &midpoint) * &(apart + &mass.times(2))).times(3) - &loss.times(4);
    let unit = [1, 0, 1, 0, 1, 0, 0];
    let d = apart.at(unit);
    let m = mass.at(unit);
    assert_eq!((d, m), (34, 56));
    assert_eq!(85 * constant.at(unit) * d, 48 * m * d.pow(4) * (d + m));
    for (polynomial, name) in [
        (&vx, "X"),
        (&vy, "Y"),
        (&midpoint, "B"),
        (&constant, "constant"),
        (&linear, "linear"),
    ] {
        polynomial.check_nonnegative(name);
    }
    assert_eq!(constant.0.get(&[3, 0, 3, 0, 0, 0, 0]), Some(&1536));
    println!("constant coefficient of b^3 d^3: 1536");
}

fn candidate_offsets() -> Vec<Vec<(usize, i16)>> {
    let mut offsets = Vec::new();
    for axis in 0..CONSTANT.len() {
        for step in 1..=3 {
            offsets.push(vec![(axis, step)]);
            for other in axis + 1..CONSTANT.len() {
                for sign in [-1, 1] {
                    offsets.push(vec![(axis, step), (other, sign * step)]);
                }
            }
        }
    }
    offsets
}

/// Twice the input is a nonnegative remainder plus scaled squares.
/// If lo+hi=2*center, M_lo+M_hi-2*M_center factors as a
/// monomial times the square of a difference of monomials.
fn square_certificate(name: &str, polynomial: &Poly) -> Poly {
    let mut remainder = polynomial.times(2);
    let mut squared_part = Poly::default();
    let offsets = candidate_offsets();
    let mut squares = 0usize;
    for (&center, &negative) in polynomial.0.iter().filter(|&(_, &c)| c < 0) {
        let mut needed = -negative;
        for offset in &offsets {
            if offset
                .iter()
                .any(|&(axis, step)| i16::from(center[axis]) < step.abs())
            {
                continue;
            }
            let mut lo = center;
            let mut hi = center;
            for &(axis, step) in offset {
                lo[axis] = (i16::from(center[axis]) - step).try_into().unwrap();
                hi[axis] = (i16::from(center[axis]) + step).try_into().unwrap();
            }
            let amount = needed
                .min(*remainder.0.get(&lo).unwrap_or(&0))
                .min(*remainder.0.get(&hi).unwrap_or(&0));
            if amount <= 0 {
                continue;
            }
            assert!((0..center.len()).all(
                |axis| u16::from(lo[axis]) + u16::from(hi[axis]) == 2 * u16::from(center[axis])
            ));
            let square = &(&Poly::mono(lo, amount) + &Poly::mono(hi, amount))
                - &Poly::mono(center, 2 * amount);
            remainder.add_scaled(&square, -1);
            squared_part.add_scaled(&square, 1);
            needed -= amount;
            squares += 1;
            if needed == 0 {
                break;
            }
        }
        assert_eq!(needed, 0, "{name}: unresolved coefficient at {center:?}");
    }
    assert_eq!(&remainder + &squared_part, polynomial.times(2));
    remainder.check_nonnegative(name);
    println!(
        "{name}: {squares} scaled binomial squares, input terms {}",
        polynomial.0.len()
    );
    remainder
}

fn check_paired(local: &Coordinates) {
    let apart = &local.apart;
    let [q0, q1, q2, q3] = &local.cross;
    let [g0, g1, g2, g3] = &local.triple_adjusted;
    let (mass, midpoint, loss) = local.common();
    let vx = &(&(&(q0 + q1) * &(q2 + q3)) * apart).times(4) - &(&mass * &(g2 + g3));
    let vy = &(&(&(q0 + q2) * &(q1 + q3)) * apart).times(4) - &(&mass * &(g0 + g1));
    let mass_sq_midpoint = &mass.square() * &midpoint;
    let mass_loss = (&mass * &loss).times(4);
    let constant = &(&vx * &vy).times(3)
        + &(&(apart + &mass) * &(&(&mass * &mass_sq_midpoint).times(3) - &mass_loss));
    let linear = &(&mass_sq_midpoint * &(apart + &mass.times(2))).times(3) - &mass_loss;
    vx.check_nonnegative("paired X");
    vy.check_nonnegative("paired Y");
    square_certificate("paired B", &midpoint);
    let remainder = square_certificate("paired constant", &constant);
    square_certificate("paired linear", &linear);
    let surviving = remainder
        .0
        .get(&[4, 0, 4, 0, 0, 0, 0])
        .copied()
        .unwrap_or(0);
    assert!(surviving > 0);
    println!("paired constant remainder coefficient of b^4 d^4: {surviving}");
}

fn main() {
    let basis = Basis::new();
    let [b, x, d, y, t, e, f] = std::array::from_fn(Poly::var);
    let a = &b + &x;
    let c = &d + &y;
    let mirror = [a.clone(), b.clone(), c.clone(), d.clone(), b, a, d, c, t];
    check_mirror(&coordinates(&basis, &mirror));
    let mut paired = mirror;
    paired[0] = &paired[0] + &e;
    paired[2] = &paired[2] + &f;
    check_paired(&coordinates(&basis, &paired));
}
