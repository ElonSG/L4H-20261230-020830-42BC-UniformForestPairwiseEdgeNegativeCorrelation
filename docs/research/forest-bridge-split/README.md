# Arbitrary activities on split exterior components

Let $e=01$ and $f=23$ be disjoint marked edges in a finite graph with nonnegative edge activities. Ignore zero-weight edges. A forest is any acyclic edge subset, including the empty set, with mass the product of its activities. Delete the four terminals and examine each remaining connected component separately. For a component $C$ write $N_C(a)$ for the neighbors of terminal $a$ in $C$.

**Claim.** The marked edges have nonpositive covariance if each component meeting all four terminals satisfies at least one of the following conditions.

1. It has at most three vertices.
2. It has four vertices and some terminal has just one neighbor in it, or it has at most five vertices and two terminals together have at most two neighbors in it.
3. A terminal has exactly two neighbors $i,j$ in the component. They are joined by a bridge of the component, and deleting the bridge leaves two sides with at most three vertices each.

The conditions can differ between components. In particular the third condition allows six interior vertices, arbitrary attachments of the other three terminals, and arbitrary positive activities. A bridge here refers only to the interior component. The triangle through the terminal prevents the same edge from being a bridge of the whole graph.

## Proof

Use the terminal table of Ignacio Bolívar Centeno, whose entries are the total forest masses inducing the fifteen partitions of the four labels. Its discrete entry is positive by the empty forest. Call a table good in the sense of his quintic test, with all 64 coefficients nonnegative after adding arbitrary terminal edges. The following steps use the [fixed proof](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex), also checked against the copy at 31a60be8307f35b7ed4fd4574db30c3ce05c3bfc.

By the [product rule](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L105-L110), we can work on a single component and the four terminals without edges between terminals. By the [gluing theorem](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L243-L247), the product of good tables is good. Components missing a terminal use the [isolated-terminal proposition](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L834-L848). The [small-piece theorem](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L744-L749) handles condition 1.

For the single-neighbor case of condition 2 remove the terminal and promote its neighbor to a terminal. There are at most three interior vertices left. Restore the old terminal by the [pendant move](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L549-L555). For the two-terminal case remove both and promote their two neighbors. If they have only one common neighbor, choose a second interior vertex as a spare hub with zero extra weights. A component of size one was already covered. Again at most three vertices are interior. The [two-hub proposition](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L587-L592) restores both terminals, with arbitrary nonnegative weights and an arbitrary good background.

For condition 3 permute labels so that the terminal is 0. Write $L,R$ for the two sides, with $i\in L$ and $j\in R$. Before applying the [edge-removal proposition](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L706-L742), add any missing edges from $i,j$ to $1,2,3$ and among $1,2,3$ with positive weights. No such edge changes the interior graph or the neighbors of 0. Check all three requirements for every positive choice of the weights.

* In the graph with $ij$ removed and rescaled spokes from 0, the interior pieces have sizes $|L|,|R|$.
* Removing 0 and promoting $i$ leaves the interior sets $L\setminus\{i\},R$. The modified edge $ij$ is now a terminal edge to $j$. The interior pieces have size at most $\max(|L|-1,|R|)$.
* Promoting $j$ instead leaves pieces of size at most $\max(|L|,|R|-1)$.

In each case the tables are good by the small-piece theorem and gluing. The edge-removal proposition now gives goodness of the original piece with the added edges. Send their weights to zero. Each table entry is a polynomial and the empty forest keeps the discrete entry positive, so the [limit rule](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L140-L147) applies.

After multiplying all pieces, add the unmarked terminal edges by the same source's positivity rule. The [marked-edge proposition](https://github.com/IgnacioBolivarCenteno/spanning-forest-negative-correlation/blob/ee6a8658ce0c85ef18f165a28cc8ea59b5cec1ee/components-of-at-most-three-vertices/note.tex#L528-L537) gives the claim for positive marked activities. If either vanishes, the covariance is zero. At unit activities the total, two single-edge sums and joint sum are exactly the four counts in the [frozen target](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/blob/557846e861b088cbdcfcd24b907584be8dc4e2fe/lean/targets/proposition/Target.lean). Isolated vertices do not affect these sums.

## Checks

For the triangle calculation in the removal proof, write $x,y$ for the rescaled spoke weights and $t$ for the scale factor. Set $D=1+x+y$, $S=tD-x-y$. The old spokes are $x/S,y/S$ and the old bridge is $r=xy/D-xy/(StD)$. The normalized spoke coefficients are $a=x/(tD)$ and $b=y/(tD)$. The four mixture coefficients are $1/t^2,ka,kb,g$, with $k=1-1/t$ and $g=k(1+1/t-a-b)$. In the last three terms the replacement edge has weight $e=xy/D$. The five equalities in the Lean check compare the empty set, each single spoke, the single bridge and the connected triple. Each uses the triangle's forest subsets, with all three two-edge subsets contributing to the final cell.

The example has two interior triangles on $4,5,6$ and $7,8,9$ joined by $67$, with terminal 0 attached to 6 and 7. The other attachments are specified in [Example.rs](Example.rs). All four terminals meet this six-vertex component. It has disjoint edges and neither the three-vertex condition nor the star or triangle restriction applies to it. In both runs the program visits all $2^{19}$ subsets. At unit weights the four masses in absence/presence order $00,10,01,11$ are $42902,23708,27640,15224$. The difference $Z_{10}Z_{01}-Z_{00}Z_{11}$ is $2149072$. The second run uses repeating weights 1 through 5 and gives difference $3452078128128$.

Use Lean 4.35.0 with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Copy the fixed target into the same directory, put the directory first on the Lean path and run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean -j2 --trust=0 -DwarningAsError=true -o BridgeSplit.olean BridgeSplit.lean
leanchecker BridgeSplit
rustc -O Example.rs -o example
./example
```

The written proof uses Bolívar Centeno's results. Lean checks the size bounds, the triangle identities and the transfer from the admissible masses to the correlation inequality. The example is an independent finite check. The unrestricted question of Kahn and Winkler remains open.

The earlier discussion includes [wanghuan-520's four-vertex unit-activity computation](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/issues/2#issuecomment-8252185882) and [the two-hub construction](https://github.com/lean4human/L4H-20261230-020830-42BC-UniformForestPairwiseEdgeNegativeCorrelation/issues/2#issuecomment-8215092266). The new application permits arbitrary activities and splits at an interior bridge, including components larger than four. Codex GPT-6 developed and checked the argument and supporting files. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
