# Bridge and two-terminal reductions for uniform forest edge correlation

The frozen proposition counts every acyclic subset of a finite simple graph's edge set, keeping all vertices. The empty subset is allowed. These results concern that exact count. [Pinned target](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/blob/557846e861b088cbdcfcd24b907584be8dc4e2fe/lean/targets/proposition/Target.lean)

## Bridges

Adding a bridge to any forest that omits it preserves acyclicity, because its endpoints cannot be connected after deletion of the bridge. Deleting it is the inverse map. For prescribed edges that exclude the bridge, the two possibilities for the bridge are therefore equinumerous. Lean proves that the pairwise count inequality is an equality when a marked edge is a bridge, and that deleting an unmarked bridge preserves the comparison for the two marks.

## Two-terminal separations

Suppose a graph is a union of two edge-disjoint graphs meeting in exactly two distinct vertices, with one marked edge on each side. A forest on each side is valid in the union unless both forests connect the two terminals. In fact, a cycle that uses edges from both sides must switch sides at both terminals, and thus gives a path between the terminals on each side. Conversely, two such paths give a cycle because their interiors are disjoint.
For each side form a table indexed by mark membership and terminal connectivity. Let $A$ and $B$ be these two tables, with index zero for absence and one for presence. The joint mark table is $A K B^{\mathsf T}$ with $K$ having rows $(1,1)$ and $(1,0)$. Its determinant is $-det(A) det(B)$. This is also the numerator of the covariance of the two mark indicators. Lean checks the determinant identity and the sign comparison.

Adding one auxiliary terminal edge on a side gives a joint table for the local mark and this edge. If the terminal edge is absent the column is the sum of the disconnected and connected columns, and if present it is the disconnected column. Its determinant is therefore the negative of that side's original determinant. When both marked edges touch a terminal on their own sides, Purbhoo's adjacent-edge theorem applies separately to the local mark and auxiliary edge in each augmented graph, including parallel auxiliary edges. The determinant rule then gives nonpositive correlation for the original marks. The graph gluing and specialization of Purbhoo's theorem are the written argument here. The integer identities and bridge reductions are the formal results. Cases where the needed local sign is unavailable remain open in this argument. [Purbhoo, Theorem 1.2](https://arxiv.org/pdf/2612.21051v1#page=2)

## Replay

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. In a Lake environment with that revision, pass this directory to `sh replay.sh /path/to/lean/environment` from any current directory. The source manifest pins this folder's copy of the original target. The separate Rust program enumerates all 16 edge subsets for each four-edge example. The square has 15 forests and marked count table `[[4,4],[4,3]]`. For a triangle with a marked pendant edge, the table is `[[4,3],[4,3]]`. With the two marks inside the triangle, adding the pendant edge doubles all four entries.

Kahn and Winkler proposed the general forest correlation question. Grimmett and Winkler gave the forest model and earlier results. Purbhoo proved the cited adjacent-edge theorem. The Lean proofs and Rust checks in this directory are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The frozen target and Mathlib retain their original repository licenses. [Grimmett and Winkler, Section 1](https://arxiv.org/pdf/math/0302185v3#page=2)

## Three-edge cuts

If the two marks belong to a three-edge cut, the covariance is nonpositive for arbitrary nonnegative weights. With positive mark weights it is strictly negative exactly when the marks belong to a common cycle in the positive-weight subgraph. The argument combines Lean-checked cut algebra with Schubr's three-terminal stability inequality. [Proof, Lean scope and triangular prism replay](ThreeEdgeCut.md)

## Four-edge matching cuts

The uniform-forest conjecture is equivalent to its restriction to two disjoint marks in a four-edge matching cut whose small side induces two disjoint edges. Replacing each arbitrary marked edge by a five-edge path realizes this shape exactly and preserves the sign of its mark-table determinant. [Reduction and validation](FourEdgeCut.md)

A rational specialization of Bado's abstract partition table shows that known local partition tests alone cannot yield the sign in this cut calculation. The test uses the same two-edge shore and four crossing edges. [Limitation and exact verification](FourPortBoundary.md)

Titov’s sufficient conditions for four-terminal composition imply a Rayleigh lower bound given by two squares. A smallest crossed tree illustrates both the bound and the matching-cut transfer. [Composition bound and exact example](FourPortComposition.md)

## Prior work and weighted extension

The cross-side determinant formula is a forest-count instance of [Wagner's Theorem 5.8](https://arxiv.org/pdf/math/0602648v1#page=26), made explicit in [Erickson's Lemma 3.1](https://arxiv.org/pdf/1008.3660v3#page=5). The present formalization uses the two membership tables directly. See [the weighted extension](WeightedReduction.md) for the specialization of Erickson's graphic matroid reduction to simple unweighted graphs and the verified multiplier when the marked edges are also replaced.
