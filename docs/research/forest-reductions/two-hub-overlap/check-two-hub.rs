use std::time::Instant;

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
const MARKS: [(usize, usize); 2] = [(0, 1), (2, 3)];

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

struct Row {
    mask: usize,
    marks: [bool; 4],
}

fn forests() -> Vec<Row> {
    let mut rows = Vec::new();
    for mask in 0..1 << ATTACHMENTS.len() {
        let mut components = Components(std::array::from_fn(|v| v));
        let forest = ATTACHMENTS
            .iter()
            .enumerate()
            .all(|(i, &pair)| mask & (1 << i) == 0 || components.add(pair));
        if !forest {
            continue;
        }
        let mut with_first = components.clone();
        let first = with_first.add(MARKS[0]);
        let second = components.clone().add(MARKS[1]);
        let both = first && with_first.add(MARKS[1]);
        rows.push(Row {
            mask,
            marks: [true, first, second, both],
        });
    }
    rows
}

fn evaluated_difference(rows: &[Row], weights: [i64; 9]) -> i64 {
    let mut weights_by_marks = [0; 4];
    for row in rows {
        let mut term = 1;
        for (edge, weight) in weights.iter().enumerate() {
            if (row.mask >> edge) & 1 != 0 {
                term *= weight;
            }
        }
        for (index, allowed) in row.marks.into_iter().enumerate() {
            if allowed {
                weights_by_marks[index] += term;
            }
        }
    }
    let [neither, first, second, both] = weights_by_marks;
    first * second - neither * both
}

fn piece_case(spokes: usize, marked: bool) -> Option<bool> {
    let first_terminal = (spokes & 1) | ((spokes >> 1) & 2);
    let second_terminal = ((spokes >> 1) & 1) | ((spokes >> 2) & 2);
    if marked {
        if first_terminal & second_terminal != 0 {
            return None;
        }
        return Some(first_terminal | second_terminal == 3);
    }
    if first_terminal == 3 && second_terminal == 3 {
        return None;
    }
    Some(first_terminal == 3 || second_terminal == 3)
}

fn check_partition(rows: &[Row]) {
    let mut counts = [0; 4];
    let mut row_at = [None; 1 << ATTACHMENTS.len()];
    for row in rows {
        row_at[row.mask] = Some(&row.marks);
    }
    for (mask, row) in row_at.into_iter().enumerate() {
        let first = (mask & 3) | ((mask >> 2) & 12);
        let second = ((mask >> 2) & 3) | ((mask >> 4) & 12);
        let link = (mask >> 8) != 0;
        for (marks, count) in counts.iter_mut().enumerate() {
            let via_hubs = piece_case(first, marks & 1 != 0)
                .zip(piece_case(second, marks & 2 != 0))
                .is_some_and(|(a, b)| u8::from(a) + u8::from(b) + u8::from(link) <= 1);
            let direct = row.is_some_and(|flags| flags[marks]);
            assert_eq!(
                via_hubs, direct,
                "attachments={mask:09b}, marks={marks:02b}"
            );
            *count += usize::from(direct);
        }
    }
    assert_eq!(counts, [270, 156, 156, 90]);
    println!("all 2048 attachment and mark choices agree; forced weights {counts:?}");
}

fn contracted_pair([a, b, c, d]: [i64; 4]) -> [(i64, i64); 2] {
    let x = 1 + a + b;
    let y = 1 + c + d;
    [
        (x * y, a * b * y + c * d * x),
        (1 + a + b + c + d, (a + c) * (b + d)),
    ]
}

fn product_difference([a, c, e, g, b, d, f, h, link]: [i64; 9]) -> i64 {
    let [l, m] = [contracted_pair([a, b, c, d]), contracted_pair([e, f, g, h])];
    let minor = |[disconnected, marked]: [(i64, i64); 2]| {
        disconnected.0 * marked.1 - marked.0 * disconnected.1
    };
    let formula = |a: i64, b: i64, c: i64, d: i64| {
        (a * d - b * c).pow(2) + a * d * (1 + a + d) + b * c * (1 + b + c)
    };
    assert_eq!(minor(l), formula(a, b, c, d));
    assert_eq!(minor(m), formula(e, f, g, h));
    let join = |(a, b), (c, d)| (1 + link) * a * c + b * c + a * d;
    assert_eq!(
        join(l[1], m[0]) * join(l[0], m[1]) - join(l[0], m[0]) * join(l[1], m[1]),
        minor(l) * minor(m)
    );
    minor(l) * minor(m)
}

fn main() {
    let started = Instant::now();
    let rows = forests();
    check_partition(&rows);
    let controls = [
        [1_i64; 9],
        [1, 0, 1, 0, 0, 1, 0, 1, 1],
        [0, 1, 0, 2, 1, 0, 2, 0, 1],
        [1, 2, 2, 3, 1, 0, 3, 1, 2],
        [1, 0, 2, 3, 1, 0, 3, 1, 0],
    ];
    for weights in controls {
        let direct = evaluated_difference(&rows, weights);
        let factored = product_difference(weights);
        assert_eq!(direct, factored);
        println!("weights {weights:?}: direct {direct}, factored {factored}");
    }
    println!("termination: all support choices and all five weight controls checked");
    println!("elapsed_seconds {:.6}", started.elapsed().as_secs_f64());
}
