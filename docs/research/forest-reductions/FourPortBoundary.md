# A limitation of local partition tests at a four-edge matching cut

The four-edge matching-cut reduction leaves four boundary vertices on the unrestricted side. A natural approach is to replace that side by its table of terminal partition weights, then use the three-terminal stability inequalities and known four-terminal constraints to prove the sign. A member of Bado's perturbed complete-graph family shows that this approach needs additional information about the graph. The same example works when the other side is exactly the two-edge shore in the reduction. [Bado, Theorem 4.1 and its proof](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/ForestCorrelations.pdf#page=7)

## The attachment calculation

Label the four exterior vertices `0,1,2,3`. Join `0` to `2` and `1` to `3` by internally disjoint three-edge paths with new internal vertices. All six new edges have weight one. The four internal vertices induce two edges, and the four crossing edges form a matching. Mark the first segment of each path.

For a fixed exterior forest, a full path has the same effect on cycles as one added edge between its endpoints. A single added edge is allowed when it joins two terminal blocks. Adding both edges also requires avoiding the two complementary pair partitions `01|23` and `03|12`. In those partitions neither edge separately forms a cycle, but together they do. In the discrete state all four inclusion choices are allowed. In the state `02|13` neither full path is allowed.

Let `M` be the resulting table for the two full paths. Without a full path there are seven choices of its segments, with four omitting the mark and three containing it. A full path has one choice that contains the mark. Therefore the table for the marked segments is `A M Aᵀ`, where `A = [[4,0],[3,1]]`. Its determinant is `16 det(M)`. A positive determinant corresponds to positive covariance for the normalized table.

## A rational specialization of Bado's family

In the exterior weighted complete graph set the weights of `02` and `13` to one and the other four weights to one quarter. Use its forest partition masses with discrete mass normalized to one. As in Bado's construction, add `1/8` to the all-connected mass. The entries below have been multiplied by 16. Each digit string records the block index of vertices `0,1,2,3` in order.

| Partition | 0000 | 0001 | 0010 | 0011 | 0012 | 0100 | 0101 | 0102 | 0110 | 0111 | 0112 | 0120 | 0121 | 0122 | 0123 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Mass | 27 | 9 | 9 | 1 | 4 | 9 | 16 | 16 | 1 | 9 | 4 | 4 | 16 | 4 | 16 |

For these parameters Bado's sufficient stability condition (9) evaluates to `7/256 > 0`. We use his matrix stability implication. Lean verifies the rational evaluation and the following three checks on the explicit table.

- All four three-terminal marginals satisfy both the lower inequality for the three-terminal defect and the upper stability inequality. The defects have positive margins after clearing denominators.
- Each of the three complementary pair inequalities holds with equality.
- The four exact triple defects vanish, since only the all-connected mass changed. The six matrices in Bolívar Centeno's Theorem 1.2 are therefore zero. [Bolívar Centeno, Theorem 1.2 and Section 7](https://zenodo.org/records/25731986/files/forest-edge-bound-1-011243.pdf#page=12)

In the order `00,01,10,11`, the full-path table is `[[145,68],[68,32]]`. After attaching the paths the table is `[[2320,2012],[2012,1745]]`, of determinant `256`. This is the same positive sign as in Bado’s calculation for the two full edges. The subdivision transfers it to the crossing segments. Lean checks the table and the multiplier. The 4,096-subset Rust control uses the actual unperturbed graph. At scale 256 it gives `[[36608,31808],[31808,27632]]`, exactly 16 times the Lean table on the unperturbed mass scale. That latter table has determinant `-768`.

Bado proves that no weighted graph realizes his perturbed family. The zero exact triple defects force each positive-support component outside the terminals to meet at most two terminals, by the equality case of the three-terminal inequality. Effective edge weights are then fixed by the one-pair masses, and they recover the unperturbed complete graph's all-connected mass. The positive determinant above refutes sufficiency of the selected local tests for the matching-cut calculation. The forest conjecture for actual graphs remains open.

Bado supplied the abstract family and its stability and nonrealizability arguments. Bolívar Centeno identifies the vanishing four-terminal matrices for this family. The additions here are the rational specialization, exact attachment calculation in the matching-cut setting and reproducible Lean and Rust checks. The original additions are available under CC BY 4.0.
