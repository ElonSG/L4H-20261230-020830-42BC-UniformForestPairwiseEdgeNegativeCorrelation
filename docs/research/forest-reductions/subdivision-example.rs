fn table(n: usize, first: usize, second: usize, missing_weight: u32) -> [[u32; 2]; 2] {
    let mut table = [[0; 2]; 2];
    for mask in 0..(1usize << n) {
        let mut component: Vec<_> = (0..n).collect();
        let mut acyclic = true;
        for i in 0..n {
            if mask & (1 << i) == 0 {
                continue;
            }
            let left = component[i];
            let right = component[(i + 1) % n];
            if left == right {
                acyclic = false;
                break;
            }
            for label in &mut component {
                if *label == right {
                    *label = left;
                }
            }
        }
        if acyclic {
            let missing = n as u32 - mask.count_ones();
            table[(mask >> first) & 1][(mask >> second) & 1] += missing_weight.pow(missing);
        }
    }
    table
}

fn main() {
    let weighted = table(4, 0, 2, 3);
    let subdivided = table(8, 0, 4, 1);
    assert_eq!(weighted, [[144, 48], [48, 15]]);
    assert_eq!(subdivided, [[64, 64], [64, 63]]);
    println!("Original, 16 edge subsets: {weighted:?} at integer scale 3^4.");
    println!("Subdivision, 256 edge subsets: {subdivided:?}.");
}
