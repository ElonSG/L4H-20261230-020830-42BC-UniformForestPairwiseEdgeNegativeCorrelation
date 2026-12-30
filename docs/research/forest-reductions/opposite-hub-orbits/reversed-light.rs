use super::{coordinates, orbit, Basis, CONSTANT, Exponents, Poly};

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

fn square_cover(name: &str, polynomial: &Poly) -> (bool, Poly) {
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
    (complete, squared)
}

fn verify_chart(local: &super::Coordinates, explicit_square: &Poly) {
    let (_, midpoint) = local.common();
    let (covered, binomial_squares) =
        square_cover("reversed-light midpoint", &(&midpoint - explicit_square));
    assert!(covered, "the midpoint square decomposition must close");
    let total_squares = &explicit_square.times(2) + &binomial_squares;
    orbit(local, &total_squares, 2);
}

pub(super) fn verify(basis: &Basis) {
    let [b, u, d, a, link, increment_gap, lower_increment, offset, r] =
        std::array::from_fn(Poly::var);
    let larger_imbalance = &u + &a;
    let two_b = b.times(2);
    let two_d = d.times(2);
    let lower_offset = &lower_increment + &offset;
    let upper_offset = &increment_gap + &lower_offset;
    let common = &(&a.square().times(3) + &(&u * &a).times(3))
        + &(&(&two_b + &two_d) * &a);
    let left_form = &(&link * &r) - &(&u * &(&u + &two_d));
    let t_offset = &link * &offset;
    let t_gap = &link * &increment_gap;

    for (label, x, y, square) in [
        ("x <= y", &a, &larger_imbalance, &(&r * &(&(&t_offset - &common).square()
            + &(&t_gap - &(&a * &(&a + &two_b))).square()))
            + &(&offset * &left_form.square())),
        ("x >= y", &larger_imbalance, &a, &r * &(
            &(&t_offset - &(&(&common + &u.square()) + &(&two_b * &u))).square()
            + &(&t_gap - &(&(&(&a.square() + &(&u * &a).times(3)) + &u.square())
                + &(&(&two_b * &larger_imbalance) + &(&u * &increment_gap)))).square())),
    ] {
        let heavy = &(&b + x) + &offset;
        let second_heavy = &(&d + y) + &r;
        let weights = [
            &heavy + &upper_offset, &b + &offset, &second_heavy + &lower_offset, d.clone(),
            b.clone(), heavy, &d + &r, second_heavy, link.clone(),
        ];
        println!("same-hub larger heavy spokes, e >= f >= s, {label}");
        verify_chart(&coordinates(basis, &weights), &square);
    }

    let upper_increment = &increment_gap + &lower_increment;
    let widened_offset = &offset + &link;
    let first_heavy = &(&b + &a) + &widened_offset;
    let second_heavy = &(&d + &larger_imbalance) + &r;
    let right_form = &(&link * &r) - &(&u * &(&(&larger_imbalance + &two_d) + &r));
    let extra = &t_gap - &(&a * &(&u + &two_d));
    let square = &(&upper_increment * &right_form.square()) + &(&r * &extra.square());
    let weights = [
        &first_heavy + &upper_increment, &b + &widened_offset, second_heavy.clone(), &d + &r,
        b, first_heavy, d, &second_heavy + &lower_increment, link,
    ];
    println!("opposite-hub larger heavy spokes, e >= f, x <= y, s >= link");
    verify_chart(&coordinates(basis, &weights), &square);
}
