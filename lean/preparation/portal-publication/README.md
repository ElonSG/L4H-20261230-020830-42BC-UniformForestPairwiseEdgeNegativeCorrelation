# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are distinct edges negatively correlated in a uniform random forest?

## Original statement

    Let $F$ be uniform over all acyclic edge subsets of a finite simple graph $G$. For every pair of distinct edges $e,f$ of $G$, is $\Pr(e\in F\mid f\in F)\le\Pr(e\in F)$?

## Source or original work

    The Garden credits Robin Pemantle, who records Peter Winkler’s question on negative dependence. Jeff Kahn states the distinct pair conjecture explicitly. Gupta credits Kahn and Winkler. The count uses the definition by @ishaanzee. Kevin Purbhoo treats incident edges.

## Definitions and assumptions

    Keep the entire vertex set, including isolated vertices. Include the empty forest. Impose no size, maximality or connectivity constraint. The two edges may share a vertex. The singleton forest containing $f$ gives the conditioning event positive probability.
