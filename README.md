# Are distinct edges negatively correlated in a uniform random forest?

## Original statement

Let $F$ be uniform over all acyclic edge subsets of a finite simple graph $G$. For every pair of distinct edges $e,f$ of $G$, is $\Pr(e\in F\mid f\in F)\le\Pr(e\in F)$?

## Source or original work

The Garden credits Robin Pemantle, who records Peter Winkler’s question on negative dependence. Jeff Kahn states the distinct pair conjecture explicitly. Gupta credits Kahn and Winkler. The count uses the definition by @ishaanzee. Kevin Purbhoo treats incident edges.

## Definitions and assumptions

Keep the entire vertex set, including isolated vertices. Include the empty forest. Impose no size, maximality or connectivity constraint. The two edges may share a vertex. The singleton forest containing $f$ gives the conditioning event positive probability.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Negative association in uniform forests

https://www.openproblemgarden.org/op/negative_association_in_uniform_forests

Paper 6b286d1006da574868d05def / 5 / root

SHA-256: 946d88192a30cb08b55ab89804c5ca34d6f340ad5dbd1a0bc4b702ac4173a6b0

Open Problem Garden 1757, opening conjecture and display

Conjecture Let $ G $ be a finite graph, let $ e,f \in E(G) $, and let $ F $ be the edge set of a forest chosen uniformly at random from all forests of $ G $. Then \[ {\mathbb P}(e \in F \mid f \in F) \le {\mathbb P}(e \in F) \]
