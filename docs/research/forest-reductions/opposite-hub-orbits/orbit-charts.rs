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

fn glued_stars_acyclic(left: usize, right: usize) -> bool {
    let mut neighbors = [0u16; 12];
    for (side, code) in [left, right].into_iter().enumerate() {
        for terminal in 0..4 {
            let center = 4 + 4 * side + ((code >> (2 * terminal)) & 3);
            neighbors[terminal] |= 1 << center;
            neighbors[center] |= 1 << terminal;
        }
    }
    while let Some(leaf) = neighbors.iter().position(|mask| mask.count_ones() == 1) {
        let neighbor = neighbors[leaf].trailing_zeros() as usize;
        neighbors[leaf] = 0;
        neighbors[neighbor] &= !(1 << leaf);
    }
    neighbors.iter().all(|&mask| mask == 0)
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
        for &left in &kinds {
            for &right in &kinds {
                assert_eq!(
                    glued_stars_acyclic(left, right),
                    rank(join(left, right)) == rank(left) + rank(right)
                );
            }
        }
        println!("partition gluing: all {} pairs checked", kinds.len().pow(2));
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

fn check_orbit() {
    let permutations = [
        [0, 1, 2, 3], [1, 0, 2, 3], [0, 1, 3, 2], [1, 0, 3, 2],
        [2, 3, 0, 1], [3, 2, 0, 1], [2, 3, 1, 0], [3, 2, 1, 0],
    ];
    for (i, permutation) in permutations.iter().enumerate() {
        assert!(!permutations[..i].contains(permutation));
    }
    for terminal in 0..4 {
        let mut counts = [0; 4];
        for permutation in &permutations {
            counts[permutation[terminal]] += 1;
        }
        assert_eq!(counts, [2; 4]);
    }
    for (a, b) in PAIRS {
        let mut counts = [0; 4];
        for permutation in &permutations {
            let (u, v) = (permutation[a], permutation[b]);
            let edge = (u.min(v), u.max(v));
            let index = PAIRS.iter().position(|&pair| pair == edge).unwrap();
            counts[index] += 1;
        }
        assert_eq!(counts, [2; 4]);
    }
    for pairing in [[(0, 2), (1, 3)], [(0, 3), (1, 2)]] {
        let initial = partition_where(&pairing);
        let mut fixed = 0;
        let mut partitions = BTreeMap::new();
        for permutation in &permutations {
            let image = pairing.map(|(a, b)| (permutation[a], permutation[b]));
            let code = partition_where(&image);
            *partitions.entry(code).or_insert(0) += 1;
            fixed += usize::from(code == initial);
        }
        assert_eq!(partitions.len(), 2);
        assert!(partitions.values().all(|&count| count == 4));
        assert_eq!(fixed, 4);
    }
    println!("terminal relabeling: eight distinct actions with balanced coordinates");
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
    fn has_nonnegative_coefficients(&self) -> bool {
        self.0.values().all(|&coefficient| coefficient >= 0)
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

struct Demand {
    center: Exponents,
    needed: i128,
    pairs: Vec<(Exponents, Exponents)>,
}

fn binomial_square(left: Exponents, right: Exponents, weight: i128) -> Poly {
    assert!(weight > 0);
    let common: Exponents = std::array::from_fn(|axis| left[axis].min(right[axis]));
    let half_difference = |power: Exponents| {
        std::array::from_fn(|axis| {
            let difference = power[axis] - common[axis];
            assert_eq!(difference % 2, 0);
            difference / 2
        })
    };
    let binomial = &Poly::mono(half_difference(left), 1)
        - &Poly::mono(half_difference(right), 1);
    &Poly::mono(common, weight) * &binomial.square()
}

fn square_cover(name: &str, polynomial: &Poly) -> bool {
    let positive: Vec<_> = polynomial.0.iter()
        .filter_map(|(&exponent, &coefficient)| (coefficient > 0).then_some(exponent))
        .collect();
    let mut demands: Vec<_> = polynomial.0.iter().filter(|&(_, &coefficient)| coefficient < 0)
        .map(|(&center, &coefficient)| {
            let pairs = positive.iter().filter_map(|&left| {
                let twice = center.map(|entry| entry.checked_mul(2).unwrap());
                let mut right = CONSTANT;
                for axis in 0..center.len() {
                    right[axis] = twice[axis].checked_sub(left[axis])?;
                }
                (left < right && polynomial.0.get(&right).is_some_and(|&c| c > 0))
                    .then_some((left, right))
            }).collect();
            Demand { center, needed: -coefficient, pairs }
        }).collect();
    demands.sort_by_key(|demand| demand.pairs.len());

    let doubled = polynomial.times(2);
    let mut remainder = doubled.clone();
    let mut squared = Poly::default();
    let mut capacity_used = 0usize;
    let mut uncovered = Vec::new();
    for demand in &demands {
        let mut needed = demand.needed;
        while needed > 0 {
            let capacity = |&(left, right): &(Exponents, Exponents)| {
                remainder.0.get(&left).copied().unwrap_or(0)
                    .min(remainder.0.get(&right).copied().unwrap_or(0))
            };
            let Some(pair) = demand.pairs.iter().max_by_key(|pair| capacity(pair)) else {
                break;
            };
            let used = capacity(pair).min(needed);
            if used <= 0 {
                break;
            }
            let (left, right) = *pair;
            assert!(left.iter().zip(right).zip(demand.center)
                .all(|((&a, b), c)| u16::from(a) + u16::from(b) == 2 * u16::from(c)));
            let two_monomials = &Poly::mono(left, used) + &Poly::mono(right, used);
            let square = &two_monomials - &Poly::mono(demand.center, 2 * used);
            squared.add_scaled(&binomial_square(left, right, used), 1);
            remainder.add_scaled(&square, -1);
            needed -= used;
            capacity_used += 1;
        }
        if needed != 0 {
            uncovered.push((demand.center, needed, demand.pairs.len()));
        }
    }
    assert_eq!(&remainder + &squared, doubled);
    let complete = remainder.has_nonnegative_coefficients();
    assert_eq!(complete, uncovered.is_empty());
    println!("{name}: squares={capacity_used} uncovered={} first={:?}",
        uncovered.len(), uncovered.first());
    complete
}

fn orbit(local: &Coordinates) -> bool {
    let apart = &local.apart;
    let [g0, g1, g2, g3] = &local.triple_adjusted;
    let (mass, midpoint, _) = local.common();
    let scaled_mass = &mass * apart;
    let x = &scaled_mass - &(g2 + g3);
    let y = &scaled_mass - &(g0 + g1);
    let variance = &x + &y;
    assert!(apart.has_nonnegative_coefficients());
    assert!(mass.has_nonnegative_coefficients());
    assert!(variance.has_nonnegative_coefficients());
    let variance_product = variance.square().times(6);
    let total = mass.times(8);
    let correction = local.full_adjusted.times(8);
    let constant = &variance_product
        + &(&(apart + &total) * &(&(&total * &midpoint).times(3) - &correction));
    let linear = &(&midpoint * &(apart + &total.times(2))).times(3) - &correction;
    let certified = [square_cover("B", &midpoint), square_cover("F", &constant),
        square_cover("J", &linear)];
    certified.iter().all(|&complete| complete)
}

fn main() {
    let basis = Basis::new();
    check_orbit();
    let [b, x, d, y, t, e, f] = std::array::from_fn(Poly::var);
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    let certified_cases = [
        ("oppositely ordered mirror imbalances and increments",
            [&b, &x, &d, &(&x + &y), &t, &(&e + &f), &f]),
        ("same order with d at least x-y",
            [&b, &(&x + &y), &(&d + &x), &y, &t, &(&e + &f), &f]),
        ("same order with d at least e-f",
            [&b, &(&x + &y), &(&d + &e), &y, &t, &(&e + &f), &f]),
        ("same order with d at least f",
            [&b, &(&x + &y), &(&d + &f), &y, &t, &(&e + &f), &f]),
        ("same order with f at least x-y",
            [&b, &(&x + &y), &d, &y, &t, &(&(&e + &f) + &x), &(&f + &x)]),
        ("same order with x-y at least t",
            [&b, &(&(&x + &y) + &t), &d, &y, &t, &(&e + &f), &f]),
    ];
    let exploratory_cases = [
        ("same order of mirror imbalances and increments",
            [&b, &(&x + &y), &d, &y, &t, &(&e + &f), &f]),
    ];
    let (cases, require_certificate) = match arguments.as_slice() {
        [] => (certified_cases.as_slice(), true),
        [mode] if mode == "--explore" => (exploratory_cases.as_slice(), false),
        _ => panic!("usage: orbit-charts [--explore]"),
    };
    for &(label, [b, x, d, y, t, e, f]) in cases {
        let a = b + x;
        let c = d + y;
        let weights = [&a + e, b.clone(), c.clone(), d.clone(),
            b.clone(), a, d.clone(), &c + f, t.clone()];
        println!("{label}");
        let complete = orbit(&coordinates(&basis, &weights));
        assert!(!require_certificate || complete, "incomplete certificate for {label}");
    }
}
