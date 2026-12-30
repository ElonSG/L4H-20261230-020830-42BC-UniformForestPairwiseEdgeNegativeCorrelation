#[derive(Clone)]
struct Components<const N: usize>([usize; N]);

impl<const N: usize> Components<N> {
    fn new() -> Self {
        Self(std::array::from_fn(|vertex| vertex))
    }

    fn add(&mut self, left: usize, right: usize) -> bool {
        let left_component = self.0[left];
        let right_component = self.0[right];
        if left_component == right_component {
            return false;
        }
        for component in &mut self.0 {
            if *component == right_component {
                *component = left_component;
            }
        }
        true
    }
}

fn counts<const N: usize>(
    edges: &[(usize, usize)],
    first: usize,
    second: usize,
) -> [[i32; 2]; 2] {
    weighted_counts::<N>(edges, first, second, |_| 1)
}

fn weighted_counts<const N: usize>(
    edges: &[(usize, usize)],
    first: usize,
    second: usize,
    weight: impl Fn(usize) -> i32,
) -> [[i32; 2]; 2] {
    let mut table = [[0; 2]; 2];
    for mask in 0..(1usize << edges.len()) {
        let mut components = Components::<N>::new();
        let acyclic = edges.iter().enumerate().all(|(i, &(u, v))| {
            mask & (1 << i) == 0 || components.add(u, v)
        });
        if acyclic {
            table[(mask >> first) & 1][(mask >> second) & 1] += weight(mask);
        }
    }
    table
}

fn main() {
    let square = [(0, 1), (1, 2), (2, 3), (3, 0)];
    let table = counts::<4>(&square, 0, 2);
    assert_eq!(table, [[4, 4], [4, 3]]);
    assert_eq!(table[0][0] * table[1][1] - table[0][1] * table[1][0], -4);
    let triangle_with_bridge = [(0, 1), (1, 2), (2, 0), (2, 3)];
    let table_with_bridge = counts::<4>(&triangle_with_bridge, 3, 0);
    assert_eq!(table_with_bridge, [[4, 3], [4, 3]]);
    let triangle = counts::<4>(&triangle_with_bridge[..3], 0, 1);
    let with_unmarked_bridge = counts::<4>(&triangle_with_bridge, 0, 1);
    assert_eq!(with_unmarked_bridge, triangle.map(|row| row.map(|n| 2 * n)));
    println!("Square, all 16 subsets: {table:?}; 15 forests; determinant -4.");
    println!("Triangle with marked bridge, all 16 subsets: {table_with_bridge:?}; 14 forests.");
    println!("Unmarked bridge: {with_unmarked_bridge:?}; its deletion gives {triangle:?}.");

    let prism = [
        (0, 3), (1, 4), (2, 5),
        (0, 1), (1, 2), (2, 0),
        (3, 4), (4, 5), (5, 3),
    ];
    let prism_table = counts::<6>(&prism, 0, 1);
    assert_eq!(prism_table, [[98, 82], [82, 52]]);
    assert_eq!(prism_table[0][0] * prism_table[1][1] -
        prism_table[0][1] * prism_table[1][0], -1628);
    println!("Triangular prism, all 512 subsets: {prism_table:?}; determinant -1628.");
    let weighted_prism = weighted_counts::<6>(&prism, 0, 1, |mask| {
        if mask & (1 << 2) == 0 { 1 } else { 2 }
    });
    assert_eq!(weighted_prism, [[147, 115], [115, 71]]);
    assert_eq!(weighted_prism[0][0] * weighted_prism[1][1] -
        weighted_prism[0][1] * weighted_prism[1][0], -2788);
    println!("Triangular prism, third crossing activity 2: {weighted_prism:?}; determinant -2788.");

    let subdivided_square = [
        (0, 4), (4, 5), (5, 6), (6, 7), (7, 1), (1, 2),
        (2, 8), (8, 9), (9, 10), (10, 11), (11, 3), (3, 0),
    ];
    let cut_vertices = [5, 6, 9, 10];
    let cross_edges: Vec<_> = subdivided_square.iter().enumerate()
        .filter(|(_, (u, v))| cut_vertices.contains(u) != cut_vertices.contains(v))
        .map(|(index, _)| index)
        .collect();
    assert_eq!(cross_edges, [1, 3, 7, 9]);
    let five_segments = counts::<12>(&subdivided_square, 1, 7);
    assert_eq!(five_segments, [[1024, 1024], [1024, 1023]]);
    assert_eq!(five_segments[0][0] * five_segments[1][1] -
        five_segments[0][1] * five_segments[1][0], -1024);
    println!("Five-edge replacements of opposite square edges, 4096 subsets: {five_segments:?}; determinant -1024.");

    let subdivided_adjacent = [
        (0, 3), (3, 4), (4, 5), (5, 6), (6, 1),
        (0, 7), (7, 8), (8, 9), (9, 10), (10, 2),
    ];
    let tree_table = counts::<11>(&subdivided_adjacent, 1, 6);
    assert_eq!(tree_table, [[256, 256], [256, 256]]);
    println!("Five-edge replacements of two incident tree edges: {tree_table:?}; determinant 0.");

    let four_ports = [
        (0, 1), (0, 3), (1, 2), (2, 3), // activity 1/4
        (0, 2), (1, 3),                 // activity 1
        (0, 4), (4, 5), (5, 2), (1, 6), (6, 7), (7, 3),
    ];
    let port_control = weighted_counts::<8>(&four_ports, 6, 9, |mask| {
        4_i32.pow(4 - (mask & 0b1111).count_ones())
    });
    assert_eq!(port_control, [[36608, 31808], [31808, 27632]]);
    println!("Unperturbed four-port graph, 4096 subsets at scale 256: {port_control:?}.");
    let crossed_tree = [(0, 4), (2, 4), (1, 5), (3, 5), (4, 5), (0, 1), (2, 3)];
    let crossed_table = counts::<6>(&crossed_tree, 5, 6);
    assert_eq!(crossed_table, [[32, 28], [28, 24]]);
    println!("Crossed tree with marked edges, all 128 subsets: {crossed_table:?}.");

    let crossed_cut = [
        (0, 4), (2, 4), (1, 5), (3, 5), (4, 5), (0, 6), (6, 7), (7, 1),
        (2, 8), (8, 9), (9, 3),
    ];
    let crossed_cut_table = counts::<10>(&crossed_cut, 5, 8);
    assert_eq!(crossed_cut_table, [[512, 496], [496, 480]]);
    println!("Crossed tree after mark subdivision, all 2048 subsets: {crossed_cut_table:?}.");
}
