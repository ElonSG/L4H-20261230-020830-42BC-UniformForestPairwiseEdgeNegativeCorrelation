# Asymmetric two-hub pieces with balanced cross masses

Use the four terminals and forest measure of the [mirror-symmetric
case](README.md). The two private hubs in the new piece have spoke
activities in terminal order
$$
(b+x+e,\ b,\ d+y+f,\ d)
\quad\text{and}\quad
(b,\ b+x,\ d,\ d+y),
$$
with link activity $t$. All seven variables $b,x,d,y,t,e,f$ are
nonnegative. The increments $e,f$ are independent. Arbitrary
interchanges within either marked pair, exchange of the marked pairs,
and interchange of the hubs give the same local conclusion.

Glue any such pieces along the four marked terminals, with disjoint
interiors. Suppose the sum of their cross-pair matrices has equal row
totals and equal column totals. Then the two marked indicators have
nonpositive covariance, strictly negative if both marks are positive
and some piece has $b,d>0$. A sufficient arrangement for the balance
condition is to match every asymmetric piece with a distinct weighted
copy with both marked pairs reversed. The two copies can have their
own private hubs. Any number of pieces from the symmetric theorem can
be added, since those pieces are already balanced. The same applies
to Zhang and Cui's hubwise-constant pieces by their local test.
[Zhang and Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2143)

## Local and common centers

For a single asymmetric piece the local centers generally differ from
$1/2$. If its cross masses in row order are $(r,s,u,v)$, reversing
both marked pairs gives $(v,u,s,r)$. For the sum of the two matrices
both row totals and both column totals coincide. For positive total
mass this fixes the common centers at $(1/2,1/2)$. The argument uses
the variance decomposition
$$
V_x = \sum_i \bigl(V_{xi}+\mu_i(p_i-1/2)^2\bigr),
\qquad
V_y = \sum_i \bigl(V_{yi}+\mu_i(q_i-1/2)^2\bigr),
$$
where $p_i,q_i$ are the actual centers of each positive-mass piece.
With nonnegative local variances the product of the total variances
dominates the sum of the products of the local variances. Each
$B_i$ is evaluated at the common centers. The reversal used to
balance the two matrices preserves $h$; the bound on the pairing
term still uses $\sum_i h_i^2/\mu_i$.

For zero cross mass the piece factors as in the symmetric case. Its
weighted reversal also has zero cross mass. Reversing either marked
pair changes the corresponding local center to its complement,
preserving the leading variance term $\mu_i p_i(1-p_i)$ or
$\mu_i q_i(1-q_i)$. It preserves each relevant sum of $G_i$ and
the midpoint $B_i$, and preserves $\kappa_i$ and $h_i^2$. This
allows the listed relabelings without changing the local test.
The sign then follows by Titov's implication from the local
inequalities all evaluated at $(z,s,t)=(M,1/2,1/2)$.
[Titov, equations (1) and (2)](https://github.com/DTitovAI/physics-commons-research/blob/270cf454e84a8bad4bf4106a2d8238735bdf8dcd/problem-63-linked-paths/proof.md)

## Exact coefficient certificate

Use the same partition algebra, $D,m,g_i,H_0,h_0,K,B_0,E$ and
scalings as the [mirror-symmetric case](README.md). Let $r_0,r_1$
and $s_0,s_1$ be the row and column totals of the **raw** cross-pair
masses. The local variance numerators are now
$$
X=4Dr_0r_1-m(g_2+g_3),\qquad
Y=4Ds_0s_1-m(g_0+g_1),
$$
with denominator $4mD^2$. At $z\ge \mu=m/D>0$, set
$w=D(z-\mu)$. Multiplication of the local expression by
$48m^2D^4(1+z)$ gives $F+Jw+Lw^2$ with
$$
\begin{aligned}
F &= 3XY+(D+m)(3m^3B_0-4mE),\\
J &= 3m^2B_0(D+2m)-4mE,\\
L &= 3m^2B_0.
\end{aligned}
$$
The generalized variance and ray identities, the sign implication,
and nonnegativity of scaled binomial squares are kernel-checked in
PairedMidpointAlgebra.lean.

The exact sparse expansion gives nonnegative coefficients for $X,Y$.
For each of $B_0,F,J$, the Rust replay expresses twice the polynomial
as a sum of scaled binomial squares plus a polynomial with nonnegative
coefficients. A triple of exponents $\alpha,\beta,\gamma$ with
$\beta+\gamma=2\alpha$ produces
$M_\beta+M_\gamma-2M_\alpha$, where $M$ denotes a monomial.
Factoring out $M_{\min(\beta,\gamma)}$ leaves the square of the
difference of two monomials. The program checks the exponent identity,
the positive multipliers, the remaining coefficients and equality of
the resulting polynomial sum. The square counts for $B_0,F,J$ are
$1,55,25$. The remaining part of $2F$ has coefficient $24576$ on
$b^4d^4$, so $F>0$ when $b,d>0$. All integer operations run with
overflow checks enabled.

Use the [same replay command](README.md#replay) as for the symmetric
case. The graph-to-partition and gluing arguments are stated above and
in the symmetric proof. The new material is available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
