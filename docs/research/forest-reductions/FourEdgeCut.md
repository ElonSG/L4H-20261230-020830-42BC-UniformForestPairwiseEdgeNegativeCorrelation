# Reducing the forest correlation question to a four-edge matching cut

The frozen uniform-forest conjecture is equivalent to its restriction to two disjoint marks in a four-edge cut with the following shape. One side consists of four vertices inducing two disjoint edges. The four crossing edges are a matching. The marks are incident to different edges on the four-vertex side. [Frozen Lean4Human target](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/blob/557846e861b088cbdcfcd24b907584be8dc4e2fe/lean/targets/proposition/Target.lean)

## Construction and exact counts

Take any finite simple graph and any two distinct marked edges. Replace each mark by a path of length five using four fresh internal vertices. Each replacement path has the form

```text
u -- x1 -- x2 -- x3 -- x4 -- v
          \______/
          small side
```

The four middle vertices `x2,x3` from the two paths form the small side. All original vertices and the four other new vertices are on the other side. The only crossing edges are `x1--x2` and `x3--x4` on each path. Their eight endpoints are distinct, including when the original marks share an endpoint. Mark the first of these crossing edges on each path. The expanded graph is simple.

From any edge subset of the expanded graph, retain the unmodified original edges and declare an original mark present exactly when all five edges of its replacement path occur. This projection preserves acyclicity in both directions. A cycle in the expanded graph that uses part of a replacement path must traverse the whole path, because the four new vertices have degree two. Contracting each traversed path to the original edge gives a cycle in the original graph. A projected cycle lifts by replacing the marked edges it uses by their full paths.

Fix an original forest. Its two path choices are independent once the original mark memberships are fixed. A present original mark lifts to the full path, which contains the selected crossing edge. For an absent original mark there are 31 path subsets. Exactly 15 contain the selected crossing edge and exactly 16 omit it. Thus, if `M` is the original forest table with row and column indicating mark membership, the expanded graph's table is `A M Aᵀ` with

```text
A = [[16, 0], [15, 1]].
```

Its determinant is `256 det(M)`. The frozen count comparison is equivalent to the determinant being nonpositive. The subdivision therefore preserves the sign and strictness. Applying the restricted conjecture to this construction would establish the original conjecture for every marked pair. The reverse implication follows because the restricted graphs are finite and simple.

## Validation and source credit

`ForestFourEdgeCut.lean` checks the five-edge subset counts for every choice of marked segment and the positive determinant multiplier. The graph projection and cut shape are established by the written construction above.

The Rust example substitutes two five-edge paths for opposite edges of a square and checks the four crossing edges. It enumerates all 4,096 subsets of the expanded graph. Its membership table is `[[1024,1024],[1024,1023]]`, with determinant `-1024 = 256 × (-4)`, in agreement with the square's table. The same code expands two incident edges of a tree and reproduces equality with table `[[256,256],[256,256]]`.

The path-counting mechanism is a series-extension specialization of the forest two-sum calculations of Wagner and Erickson. The construction here uses it on the sampled marks to force the stated matching cut and preserve the original determinant sign in the uniform measure. The original additions of the Codex GPT-6 research run are available under CC BY 4.0. [Wagner, Theorem 5.8](https://arxiv.org/pdf/math/0602648v1#page=26) · [Erickson, Section 5.2](https://hdl.handle.net/10012/4165)
