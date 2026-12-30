#[path = "reversed-light.rs"]
mod reversed_light;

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

type Exponents = [u8; 9];
const CONSTANT: Exponents = [0; 9];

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

    // If a mass monomial is positive, every monomial with smaller
    // support is positive at the same nonnegative parameter vector.
    fn check_positive_on_mass(&self, mass: &Self) {
        fn support(powers: &Exponents) -> u16 {
            powers.iter().enumerate().fold(0, |mask, (i, &power)| {
                if power > 0 { mask | (1 << i) } else { mask }
            })
        }
        let mut positive_supports = [false; 1 << 9];
        for (powers, &coefficient) in &self.0 {
            assert!(coefficient > 0);
            positive_supports[usize::from(support(powers))] = true;
        }
        for (powers, &coefficient) in &mass.0 {
            assert!(coefficient > 0);
            let mask = support(powers);
            let mut subset = mask;
            while !positive_supports[usize::from(subset)] {
                assert_ne!(subset, 0, "no strict witness for {powers:?}");
                subset = (subset - 1) & mask;
            }
        }
        println!("F strictness: all {} cross-mass monomials covered", mass.0.len());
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
        full_adjusted: k,
    }
}

impl Coordinates {
    fn common(&self) -> (Poly, Poly) {
        let [q0, q1, q2, q3] = &self.cross;
        let [g0, g1, g2, g3] = &self.triple_adjusted;
        let mass = &(q0 + q1) + &(q2 + q3);
        let midpoint =
            &(&(&mass * &self.apart) - &(&(g0 + g1) + &(g2 + g3))) + &self.pairing_total.times(4);
        (mass, midpoint)
    }
}

fn orbit(local: &Coordinates, midpoint_square: &Poly, polynomial_scale: i128) {
    let apart = &local.apart;
    let [g0, g1, g2, g3] = &local.triple_adjusted;
    let (mass, midpoint) = local.common();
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
    let shift = apart + &total;
    let linear_factor = &(apart + &total.times(2)).times(3);
    let constant_factor = &(&shift * &total).times(3);

    let constant = &variance_product
        + &(&shift * &(&(&total * &midpoint).times(3) - &correction));
    let linear = &(&midpoint * linear_factor) - &correction;

    let constant_square = constant_factor * midpoint_square;
    let linear_square = linear_factor * midpoint_square;
    assert!(constant_factor.has_nonnegative_coefficients());
    assert!(linear_factor.has_nonnegative_coefficients());
    for (name, polynomial, square) in [
        ("B", &midpoint, midpoint_square),
        ("F", &constant, &constant_square),
        ("J", &linear, &linear_square),
    ] {
        let scaled = polynomial.times(polynomial_scale);
        let remainder = &scaled - square;
        assert_eq!(&remainder + square, scaled);
        assert!(remainder.has_nonnegative_coefficients(), "{name}");
        println!("{name}: {} nonnegative remainder coefficients", remainder.0.len());
        if name == "F" {
            remainder.check_positive_on_mass(&mass);
        }
    }
}

fn main() {
    let basis = Basis::new();
    check_orbit();
    let [b, u, d, lower_imbalance, t, v, lower_increment, offset, second_offset] =
        std::array::from_fn(Poly::var);
    let higher_increment = &v + &lower_increment;
    let higher_imbalance = &u + &lower_imbalance;
    let two_b = b.times(2);
    let two_d = d.times(2);
    let gap_with_offset = &v + &offset;
    let same_order_form = &(&t * &gap_with_offset)
        - &(&u * &(&(&gap_with_offset + &higher_imbalance) + &two_b));
    let same_order_square = &lower_increment * &same_order_form.square();
    let opposite_order_form = &(&t * &second_offset)
        - &(&u * &(&(&higher_imbalance + &two_d) + &second_offset));
    let opposite_order_extra = &(&t * &v)
        - &(&lower_imbalance * &(&u + &two_d));
    let opposite_order_squares = &(&higher_increment * &opposite_order_form.square())
        + &(&second_offset * &opposite_order_extra.square());
    let reverse_order_extra = &(&t * &v) - &(&two_d * &lower_imbalance);
    let same_order_squares = &same_order_square
        + &(&second_offset * &reverse_order_extra.square());
    let a = &lower_imbalance;
    let common = &(&a.square().times(3) + &(&u * a).times(3))
        + &(&(&two_b + &two_d) * a);
    let p_same = &(&common + &u.square()) + &(&two_b * &u);
    let q_opposite = a * &(a + &two_b);
    let q_same = &(&(&a.square() + &(&u * a).times(3)) + &u.square())
        + &(&(&two_b * &higher_imbalance) + &(&u * &v));
    let t_offset = &t * &offset;
    let t_gap = &t * &v;
    let opposite_offsets_form = &(&t * &second_offset) - &(&u * &(&u + &two_d));
    let same_hub_opposite_order = &(&second_offset
        * &(&(&t_offset - &common).square() + &(&t_gap - &q_opposite).square()))
        + &(&offset * &opposite_offsets_form.square());
    let same_hub_same_order = &second_offset
        * &(&(&t_offset - &p_same).square() + &(&t_gap - &q_same).square());
    for (label, x, y, opposite_hub_square, same_hub_square) in [
        ("e >= f, x <= y", &lower_imbalance, &higher_imbalance,
            &opposite_order_squares, &same_hub_opposite_order),
        ("e >= f, x >= y", &higher_imbalance, &lower_imbalance,
            &same_order_squares, &same_hub_same_order),
    ] {
        let first_heavy = &(&b + x) + &offset;
        let second_heavy = &(&d + y) + &second_offset;
        let opposite_hub_weights = [
            &first_heavy + &higher_increment, b.clone(), second_heavy.clone(),
            &d + &second_offset, &b + &offset, first_heavy.clone(), d.clone(),
            &second_heavy + &lower_increment, t.clone(),
        ];
        let same_hub_weights = [
            &first_heavy + &higher_increment, b.clone(),
            &second_heavy + &lower_increment, d.clone(), &b + &offset,
            first_heavy, &d + &second_offset, second_heavy, t.clone(),
        ];
        println!("opposite hubs, {label}");
        orbit(&coordinates(&basis, &opposite_hub_weights), opposite_hub_square, 1);
        println!("same hub, {label}");
        orbit(&coordinates(&basis, &same_hub_weights), same_hub_square, 1);
    }
    reversed_light::verify(&basis);
}
