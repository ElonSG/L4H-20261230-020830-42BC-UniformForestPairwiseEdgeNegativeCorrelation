# A quantitative four-terminal composition bound

The four-edge matching-cut reduction allows the exterior forest to have any of the fifteen partitions of the four terminals. Bado's determinant bound and his proportional-attachment reduction cover particular exteriors. Titov's composition test covers crossed trees and their mixtures with several other pieces. For pieces passing that test, the argument below retains two squares and gives a lower bound on the Rayleigh difference. [Four-edge matching cut](FourEdgeCut.md) · [Bado, Theorems 5.1 and 6.2](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/ForestCorrelations.pdf#page=9) · [Titov, equations (1) and (2)](https://github.com/DTitovAI/physics-commons-research/blob/270cf454e84a8bad4bf4106a2d8238735bdf8dcd/problem-63-linked-paths/proof.md#2-a-sufficient-test-that-survives-parallel-gluing)

## Retaining the squares

Use Titov's normalization by the discrete boundary mass and mark the two edges 01 and 23. Let Q be the cross-pair matrix, M its total mass, C = det(Q)/M, and h the difference of the two cross-pair logarithmic coefficients. Only pieces with positive cross mass enter the test. Their masses and imbalance coefficients are denoted by μᵢ and hᵢ. Then M = Σ μᵢ and h = Σ hᵢ. Let Vₓ,Vᵧ and their local counterparts be Titov's variance terms. Write B and κ for his additive terms. Under the local test (2), at z = M and the common centres x,y,

```text
VₓVᵧ/(1+M) + M B(x,y) − κ ≥ Σ hᵢ²/μᵢ ≥ h²/M.
```

The first inequality sums the local tests. Each global variance dominates the sum of the nonnegative local variances, so their product dominates the sum of the products for individual pieces. For the second inequality, expand the sum of squares Σ (hᵢ − μᵢ h/M)²/μᵢ. Substitute in the Rayleigh identity (1) and retain the quadratic terms.

```text
Δ ≥ (1+M) [(2+M) C² + 2hC + h²/M]
  = (1+M) [2 C² + M(C+h/M)²].
```

Here Δ is the difference AB − nu with the marked activities suppressed and all masses divided by the discrete boundary mass. The lower bound is positive when (C,h) is nonzero. Titov's local certificate remains the premise for applying it to an exterior. Lean verifies the finite-sum inequality and completion of the square in `ForestCompositionBound.lean`.

## A smallest exterior beyond both hypotheses

Take two adjacent interior vertices x,y. Vertex x attaches to terminals 0 and 2, and y attaches to 1 and 3, with every attachment of weight one. Each of the two attachment matrices on the mark pairs is the identity. The interior component touches all four terminals and has rank two. Each interior vertex meets one terminal of each mark, so the same-side double-star alternative in Theorem 5.1 also fails. One interior vertex always has proportional rows on each side. To fail both hypotheses, a component must touch all four terminals and contain at least two interior vertices. It then needs at least four attachment edges and one interior edge. The example attains both lower bounds. Lean checks the one-vertex proportionality, the two minors and the geometry after replacing the marks by three-edge paths.

Titov's crossed-tree class covers this exterior. The four single cross-pair masses before normalization are 4,1,1,4, and the discrete mass is 14. The two cross pairings have exact masses 1 and 0. Thus M = 5/7, C = 3/28, and h = −1/196. The normalized Rayleigh difference is 4/49, above the two-square lower bound 177/3430. The independent Rust enumeration checks all 128 edge subsets including the two marks and obtains the table `[[32,28],[28,24]]`. It also checks all 2,048 edge subsets after replacing the marks by the three-edge paths and obtains `[[512,496],[496,480]]`. The membership determinant changes from −16 to −256, in agreement with the factor 16 of the matching-cut transfer.

For arbitrary arm weights a,b on the first marked path, c,d on the second, and link weight t, set P = (1+a)(1+b) and Q′ = (1+c)(1+d). Before inserting the marks, the exterior is a tree with forest mass n = (1+t)PQ′. Inserting the first mark closes a cycle exactly when the link and its two arms occur, dropping mass f = tabQ′. The second drops g = tcdP. Inserting both also forbids both pairs of arms with the link absent and restores the overlap counted twice when the link is present. The admissible mass is n − f − g + (t−1)abcd. The resulting Rayleigh difference is abcdPQ′ by direct expansion. Lean checks the algebra and the unit-weight numbers in `ForestSmallExterior.lean`.

Bado supplied the two structures used in the comparison. Titov supplied the composition identity, local test and crossed-tree sign theorem. The quantitative two-square consequence, the minimal exterior comparison and the Lean and Rust checks are the additions here. They are available under CC BY 4.0. The unrestricted forest conjecture remains open.
