const EDGES: [(usize,usize);19] = [
    (0,1),(2,3),(0,6),(0,7),(4,5),(4,6),(5,6),(6,7),(7,8),(7,9),(8,9),
    (1,4),(1,7),(2,5),(2,8),(3,6),(3,9),(1,6),(2,7)
];

fn check(weighted: bool) {
    let mut counts = [0u128; 4];
    for mask in 0..1usize << EDGES.len() {
        let mut blocks = [0,1,2,3,4,5,6,7,8,9];
        let mut mass = 1u128;
        for (i, &(a,b)) in EDGES.iter().enumerate() {
            if mask & (1 << i) == 0 { continue; }
            let (left,right) = (blocks[a],blocks[b]);
            if left == right {
                mass = 0;
                break;
            }
            for block in &mut blocks {
                if *block == left { *block = right; }
            }
            if weighted { mass *= (i % 5 + 1) as u128; }
        }
        counts[mask & 3] += mass;
    }
    let [z00,z10,z01,z11] = counts;
    let difference = z10*z01 - z00*z11;
    assert!(difference > 0);
    println!("{weighted} {counts:?} gap {difference}");
}

fn main() {
    check(false);
    check(true);
}
