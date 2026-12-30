# Negative forest correlation on a three-edge cut

Let the vertices of a finite simple graph be divided into two sets, with exactly three edges between the sets. Mark two of these edges, `e` and `f`, and write `g` for the third, with weight `r`. The two marks have nonpositive covariance for arbitrary nonnegative edge weights. When both marks have positive weights, the covariance is strictly negative exactly when a simple cycle in the positive-weight subgraph contains both marks.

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

## Arbitrary activity on the third edge

Write the five unnormalized terminal partition masses of either side as `w₀, h, j, k, C`, with total `Z`. Here `h,j,k` count the three single-pair states and `C` counts the all-connected state. On each side the three-terminal inequality reads

```text
Z C² ≤ (h+C)(j+C)(k+C).
```

For distinct terminals, normalize by `w₀>0` and substitute `d=C-E` and `E=hj+hk+jk` in the normalized inequality `d²+dE≤hjk`. This yields `C²-CE≤hjk`. Undoing the normalization gives `w₀ C²≤hjk+C(hj+hk+jk)`, equivalent to the displayed inequality by expansion. When two terminals coincide, their labels are always connected. Only their single-pair state and the all-connected state are possible, so both sides equal `Z C²`. If all three labels coincide, both sides equal `C³`. [Schubr, edition 17, Lemma 2.1](https://zenodo.org/records/25518439/files/negative_edge_correlation_three_terminal_forest_interface_ed17.pdf#page=7)

Each of `P₁₂,P₁₃,P₂₃` factors into the two corresponding pair-connectivity masses of the interiors. The all-connected mass `mₐ` and total `T` also factor. Multiplying the side inequalities gives `T mₐ² ≤ P₁₂ P₁₃ P₂₃`. Rearranging the same determinant gives

```text
M01 M10 - M00 M11
  = T P₁₂ + 2 r T m₁₂ + r² (T P₁₂ + P₁₃ P₂₃ - 2 T mₐ).
```

The arithmetic–geometric mean inequality shows the coefficient of `r²` is nonnegative, since the product of `T P₁₂` and `P₁₃ P₂₃` is at least `T² mₐ²`. Lean checks the homogeneous expansion and sign implication from the two side inequalities. The written proof uses the cited stability result for those premises.

For arbitrary nonnegative weights, the constant term is positive when `P₁₂>0`. With positive mark weights this is equivalent to a common cycle in the positive-weight subgraph by the same two-path argument as in the uniform case. If `P₁₂=0`, simultaneous positive values of `P₁₃,P₂₃` would put all three terminals in one positive-weight component on each side. Spanning trees of those components would give `mₐ>0`. Thus one of those pair masses vanishes and the covariance is zero.

Lean also checks the abstract example `(m₀,m₁₂,m₁₃,m₂₃,mₐ)=(1,0,0,0,1)` at `r=2`, where the determinant difference is `-2`. Those masses violate the joined stability inequality.

## Exact control and related results

In a triangular prism, cut the three edges joining the two triangles. Each triangle has one discrete forest, one forest for each single-pair partition, and three trees. Combining the two lists gives aggregate counts `(19,7,7,7,9)`. The formula gives `[[98,82],[82,52]]` and difference `1628` at `r=1`. At `r=2` it gives `[[147,115],[115,71]]` and difference `2788`. The Rust example enumerates all 512 edge subsets of the original prism and independently gives both tables. A triangle with a marked pendant edge in the same replay gives an equality control for the count convention.

Purbhoo's Theorem 1.2 covers incident marks with arbitrary weights. Schubr's Theorems 1.1 and 1.6 use three-terminal attachments and a restriction on components after deleting the four marked endpoints. Titov's extension of his earlier result permits linked cross paths with two-terminal substitutions. The proof here uses the three-edge cut and the stability inequality on each side. It allows arbitrary graphs on the two sides. [Purbhoo, Theorem 1.2](https://arxiv.org/pdf/2612.21051v1#page=2) · [Schubr, edition 17, Theorems 1.1 and 1.6](https://zenodo.org/records/25518439/files/negative_edge_correlation_three_terminal_forest_interface_ed17.pdf) · [Titov, linked cross paths](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068)

The new Lean code and this note are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Use the replay command in the parent README to check the frozen file, Lean sources and original-graph enumeration.
