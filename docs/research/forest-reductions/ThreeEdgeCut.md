# Negative forest correlation on a three-edge cut

Let the vertices of a finite simple graph be divided into two sets, with exactly three edges between the sets. Mark two of these edges, `e` and `f`, and write `g` for the third. In the weighted random forest measure, the two marks have nonpositive covariance whenever the weight `r` of `g` belongs to `[0,1]`. The other edge weights may be arbitrary nonnegative numbers. In the uniform measure the covariance is strictly negative exactly when a simple cycle contains both marks.

The model counts every acyclic subset, keeping all vertices, including isolated vertices. The empty forest has weight 1. The uniform statement therefore has the counting convention of the [fixed Lean4Human target](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/blob/557846e861b088cbdcfcd24b907584be8dc4e2fe/lean/targets/proposition/Target.lean).

## Forest decomposition

Choose a forest on each side and assign their union the product of its edge weights. Each crossing edge has two endpoint components in this union, one on each side. Partition the three crossing edge labels by equality of their ordered pairs of endpoint components. Call the five aggregate weights `m₀, m₁₂, m₁₃, m₂₃, mₐ`, where `mᵢⱼ` is the weight of the partition with exactly the indicated pair in one block and `mₐ` is the weight of the single-block partition. Their sum is `T`.

With the interior forests fixed, a choice of crossing edges is valid exactly when it uses at most one edge per block. To see this, contract the interior trees. Any cycle crossing the cut yields a closed trail with distinct crossing edges in the resulting bipartite multigraph. A nonempty such trail using at most three edges has length two. Conversely, if two chosen crossing edges become parallel, the side paths between their endpoints together with the two crossing edges give a cycle. A side path may have length zero. In the simple graph the two distinct edges cannot have both endpoints in common. The Lean file `ForestCutGeometry.lean` checks the two- and three-edge acyclicity criteria directly via reachability.

A forest with given marked memberships is uniquely specified by the two interior forests and the three crossing-edge choices. Put `Pᵢⱼ=mᵢⱼ+mₐ`, and suppress the weights of the marked edges. The four membership weights are

| e present | f absent | f present |
| --- | ---: | ---: |
| No | `(1+r)T` | `T+r(T-P₂₃)` |
| Yes | `T+r(T-P₁₃)` | `T-P₁₂+r m₀` |

For instance, with both marks present and `g` absent, the two marks must belong to different blocks. With all three present the partition must be discrete. Multiplying the present row and column by the respective mark weights restores the original membership table. If either mark has weight zero its indicator is constant.

## Sign and strictness

For the table `M` above, direct expansion gives

```text
M01 M10 - M00 M11
  = (1+r)² T m₁₂ + (1+r)(1-r) T mₐ + r² P₁₃ P₂₃.
```

All three terms are nonnegative for `0 ≤ r ≤ 1`. A membership table yields nonpositive covariance exactly when this difference is nonnegative, by expanding the two marginal weights and cancelling. In particular this implies the frozen count inequality when `r=1` and all weights are 1. Lean checks the table expansion and the sign in `ForestThreeEdgeCut.lean`. The identification between the aggregate table and the frozen graph counts uses the written decomposition above.

At `r=1`, the difference is positive if `P₁₂>0`. If `m₁₂>0` the first term is positive. If `mₐ>0` then the last term is positive. In the uniform graph model, `P₁₂>0` is equivalent to the existence of a common cycle. A cycle through both marks uses exactly those two crossing edges because every cycle crosses a vertex cut an even number of times. Its two interior paths give an admissible pair of side forests for `P₁₂`. The converse follows by joining the two corresponding side paths. If `P₁₂=0`, at least one of `P₁₃,P₂₃` also vanishes. Otherwise the endpoints of all three crossing edges are mutually connected on each full side by transitivity. A spanning tree of each affected side component would then give an interior choice with `mₐ>0`. Thus the difference vanishes in the remaining case.

The five abstract masses alone do not give the sign for every `r>1`. Lean evaluates the difference at `(m₀,m₁₂,m₁₃,m₂₃,mₐ)=(1,0,0,0,1)` and `r=2) as `-2`. This is an algebraic example with no asserted graph realization.

## Exact control and related results

In a triangular prism, cut the three edges joining the two triangles. Each triangle has one discrete forest, one forest for each single-pair partition, and three trees. Combining the two lists gives aggregate counts `(19,7,7,7,9)`. The formula gives `[[98,82],[82,52]]` and difference `1628`. The Rust example enumerates all 512 edge subsets of the original prism and independently gives the same four counts. A triangle with a marked pendant edge in the same replay gives an equality control for the count convention.

Purbhoo's Theorem 1.2 covers incident marks with arbitrary weights. Schubr's Theorems 1.1 and 1.6 use three-terminal attachments and a restriction on components after deleting the four marked endpoints. Titov's later result permits linked cross paths with two-terminal substitutions. The proof here uses a bound on the number of edges crossing a vertex cut and the weight of the single unmarked crossing edge. It places no structural restriction on the two interior graphs and uses no incident-edge theorem. [Purbhoo, Theorem 1.2](https://arxiv.org/pdf/2612.21051v1#page=2) · [Schubr, edition 17, Theorems 1.1 and 1.6](https://zenodo.org/records/25518439/files/negative_edge_correlation_three_terminal_forest_interface_ed17.pdf) · [Titov, linked cross paths](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068)

The new Lean code and this note are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Use the replay command in the parent README to check the frozen file, Lean sources and original-graph enumeration.
