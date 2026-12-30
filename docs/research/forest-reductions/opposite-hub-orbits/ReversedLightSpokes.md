# Reversing the light activities of one terminal pair

Mark the edges $01$ and $23$ and use the eight-copy construction
from the [orbit proof](README.md). Use separate interior vertices for each
copy, including copies with the same labelled weights. All parameters below
are nonnegative. The hub-link activity is $t$. The two hub vectors are in
terminal order.

| Larger heavy activities | First hub | Second hub | Extra hypotheses |
| --- | --- | --- | --- |
| Same hub | $(b+s+x+e,b+s,d+r+y+f,d)$ | $(b,b+s+x,d+r,d+r+y)$ | $e\ge f\ge s$ |
| Opposite hubs | $(b+s+x+e,b+s,d+r+y,d+r)$ | $(b,b+s+x,d,d+r+y+f)$ | $e\ge f,\ x\le y,\ s\ge t$ |

On pair $01$, the larger light activity and the smaller heavy activity
meet at terminal $1$. On pair $23$, the larger light activity
continues to meet the larger heavy activity. For example, in the first
row with $(b,s,x,e,d,r,y,f,t)=(1,2,2,6,2,1,1,3,1)$, the two hub
vectors are $(11,3,7,2)$ and $(1,5,3,4)$. The larger light activity
of the first pair is $3$ at terminal $1$, where the smaller heavy
activity is $5$. In the earlier layout, the same parameters give
$(11,1,7,2)$ and $(3,5,3,4)$, with the $3$ at terminal $0$.
Direct enumeration of the nine base edges of the new piece gives
$B=315220$, $F=591582622391808$ and $J=46783965228$.

Each orbit satisfies Titov's local test. Any finite assembly of these orbits,
with otherwise disjoint interiors, has nonpositive
marked-edge covariance. For positive mark activities the covariance is
strictly negative exactly when some base copy has a positive-weight cross
path. Equivalently, the positive-weight graph contains a simple cycle
through both marks. The path and equality arguments in the orbit proof
apply to both cases.

The nonpositive sign for arbitrary two-hub pieces already follows from
Bolívar Centeno's Theorem 1.2. These certificates establish Titov's specific
test for all permissible centers and masses and give the strict sign.
[Bolívar Centeno, Theorem 1.2](https://doi.org/10.5281/zenodo.25544843) ·
[Titov, equation (2)](https://github.com/DTitovAI/physics-commons-research/blob/270cf454e84a8bad4bf4106a2d8238735bdf8dcd/problem-63-linked-paths/proof.md)

## Exact certificate

In the first row use two charts, $x\le y$ and $x\ge y$. Write the
larger imbalance as the smaller plus a nonnegative gap, $f=s+f_0$,
and $e=f+e_0$. In the second row use $s=t+s_0$, $y=x+u$
and $e=f+e_0$. These substitutions cover the stated ranges including
their boundaries.

The program enumerates forests on the nine base edges and uses the same
partition coordinates and ray coefficients $B,F,J$ as the orbit proof.
In each chart it subtracts an explicit sum of weighted squares from
$B$. On twice the remainder, it matches each negative monomial with
a pair of positive monomials whose exponents have that midpoint.
If the positive exponents are $p,q$, their componentwise minimum
is $c$. The checked contribution is
$M_c(M_{(p-c)/2}-M_{(q-c)/2})^2$, times a positive integer.
The program expands these squares and checks polynomial equality,
the nonnegative remainder, and the corresponding remainders of
$2F$ and $2J$. Positive support witnesses in the constant
remainder give strictness whenever the cross mass is positive.

The two same-hub charts use seven and eight additional squares and
check 152 and 153 cross-mass monomials, respectively. The opposite-hub
chart uses fourteen additional squares and checks 155 mass monomials.
The Lean declarations for the ray and strictness implications are
unchanged. The exact integer checks run in Rust with overflow checks
enabled. Use the [orbit replay](README.md#replay) for both.

Titov's test for the general layout with reversed light activities
remains open here. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
