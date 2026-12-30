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

type Exponents = [u8; 5];
const CONSTANT: Exponents = [0; 5];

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
    fn at(&self, values: [i128; 5]) -> i128 {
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

fn main() {
    let basis = Basis::new();
    let [b, x, d, y, t] = std::array::from_fn(Poly::var);
    let a = &b + &x;
    let c = &d + &y;
    let weights = [a.clone(), b.clone(), c.clone(), d.clone(), b, a, d, c, t];
    let (p, n2, n3) = symbolic(&basis, &weights);
    let empty = &p[basis.apart];
    assert_eq!(empty.0.get(&CONSTANT), Some(&1));
    let cross = PAIRS.map(|pair| &p[partition_where(&[pair])]);
    assert_eq!(cross[0], cross[3]);
    assert_eq!(cross[1], cross[2]);
    let m = cross[0] + cross[1];
    let m = m.times(2);
    let [p0, pp, pm] =
        [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]].map(|e| partition_where(&e));
    // The three pair-matching logarithm coefficients use denominator 2 D^2.
    let l0 = &(empty * &p[p0]).times(2) - &n2[p0];
    let lp = &(empty * &p[pp]).times(2) - &n2[pp];
    let lm = &(empty * &p[pm]).times(2) - &n2[pm];
    let h = &lp - &lm;
    let total = &(&lp + &lm) - &l0.times(2);
    let g: [Poly; 4] = std::array::from_fn(|i| {
        let v: Vec<_> = (0..4).filter(|j| *j != i).collect();
        let key = partition_where(&[(v[0], v[1]), (v[0], v[2])]);
        // G uses denominator 4 D^2, one factor of two larger than h and H.
        &(&((empty * &p[key]).times(2)) - &n2[key]).times(2) + &(&lp + &lm)
    });
    assert_eq!(g[0], g[1]);
    assert_eq!(g[2], g[3]);
    let full = *basis.kinds.last().unwrap();
    let k = &(&(&(&empty.square() * &p[full]).times(6) - &(empty * &n2[full]).times(3))
        + &n3[full].times(2))
        + &(empty * &(&(&l0 - &lp) - &lm)).times(3);
    let md = &m * empty;
    let vx = &md - &(&g[2] + &g[3]);
    let vy = &md - &(&g[0] + &g[1]);
    let q_b = &(&md - &(&(&g[0] + &g[1]) + &(&g[2] + &g[3]))) + &total.times(4);
    let e = &(&m * &k).times(2) + &h.square().times(3);
    let combined = empty + &m;
    let c0 = &(&(&m * &vx) * &vy).times(3)
        + &(&combined * &(&(&m.square() * &q_b).times(3) - &e.times(4)));
    let c1 = &(&(&m * &q_b) * &(empty + &m.times(2))).times(3) - &e.times(4);
    let unit = [1, 0, 1, 0, 1];
    assert_eq!(empty.at(unit), 34);
    assert_eq!(m.at(unit), 56);
    // Positivity of the cleared constant agrees with the separate Lean unit case, 1/85.
    let scale = 48 * m.at(unit) * empty.at(unit).pow(4);
    assert_eq!(
        85 * c0.at(unit) * empty.at(unit),
        scale * (empty.at(unit) + m.at(unit))
    );
    for (polynomial, name) in [
        (&vx, "X"),
        (&vy, "Y"),
        (&q_b, "B"),
        (&c0, "constant"),
        (&c1, "linear"),
    ] {
        polynomial.check_nonnegative(name);
    }
    assert_eq!(c0.0.get(&[3, 0, 3, 0, 0]), Some(&1536));
    println!("constant coefficient of b^3 d^3: 1536");
}
