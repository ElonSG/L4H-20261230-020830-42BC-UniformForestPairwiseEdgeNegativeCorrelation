#[derive(Clone)]
struct Components([usize; 4]);

impl Components {
    fn new() -> Self {
        Self([0, 1, 2, 3])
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

fn counts(edges: &[(usize, usize)], first: usize, second: usize) -> [[i32; 2]; 2] {
    let mut table = [[0; 2]; 2];
    for mask in 0..(1usize << edges.len()) {
        let mut components = Components::new();
        let acyclic = edges.iter().enumerate().all(|(i, &(u, v))| {
            mask & (1 << i) == 0 || components.add(u, v)
        });
        if acyclic {
            table[(mask >> first) & 1][(mask >> second) & 1] += 1;
        }
    }
    table
}

fn main() {
    let square = [(0, 1), (1, 2), (2, 3), (3, 0)];
    let table = counts(&square, 0, 2);
    assert_eq!(table, [[4, 4], [4, 3]]);
    assert_eq!(table[0][0] * table[1][1] - table[0][1] * table[1][0], -4);
    let triangle_with_bridge = [(0, 1), (1, 2), (2, 0), (2, 3)];
    let table_with_bridge = counts(&triangle_with_bridge, 3, 0);
    assert_eq!(table_with_bridge, [[4, 3], [4, 3]]);
    let triangle = counts(&triangle_with_bridge[..3], 0, 1);
    let with_unmarked_bridge = counts(&triangle_with_bridge, 0, 1);
    assert_eq!(with_unmarked_bridge, triangle.map(|row| row.map(|n| 2 * n)));
    println!("Square, all 16 subsets: {table:?}; 15 forests; determinant -4.");
    println!("Triangle with marked bridge, all 16 subsets: {table_with_bridge:?}; 14 forests.");
    println!("Unmarked bridge: {with_unmarked_bridge:?}; its deletion gives {triangle:?}.");
}
