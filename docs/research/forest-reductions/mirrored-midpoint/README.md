# Parallel gluing of mirror-symmetric two-hub pieces

For a finite graph with nonnegative edge activities, give each forest
weight equal to the product of its edge activities and normalize over all
forests. Let the two marked edges have distinct endpoints, with marked
pairs $01$ and $23$. After removing the marks, take a union of pieces
sharing only these four terminals. Each piece has two private hubs $u,v$.
The spoke activities at $u$, in terminal order, are $a,b,c,d$.
At $v$ they are $b,a,d,c$. The hub link has activity $t$. All five
parameters are nonnegative and may vary independently from piece to
piece. A missing edge has activity zero. Then the two marked edge
indicators have nonpositive covariance. The covariance is strictly
negative when both marks and all eight spokes of at least one piece
have positive activity.

The statement also permits two-terminal replacements of individual
nonmarked edges when the resulting effective activities have the stated
symmetry. A network meeting its exterior only at its two terminals
contributes its positive disconnected forest mass times an edge of
activity equal to its connected forest mass divided by its disconnected
mass. The scalar cancels when normalizing the forest measure.

## Midpoint reduction

Use the partition algebra and logarithmic coordinates of [Titov,
equations (1) and (2)](https://github.com/DTitovAI/physics-commons-research/blob/270cf454e84a8bad4bf4106a2d8238735bdf8dcd/problem-63-linked-paths/proof.md).
Write $P$ for the vector of raw forest masses $p_{\pi}$ over all
fifteen terminal partitions and let $D=p_{0|1|2|3}$. The empty forest
contributes $1$ to $D$. Write $A=P-D\cdot 1$, where $1$ denotes
the all-apart partition. The raw rank-two and rank-three products in the
certificate come from $A^2$ and $A^3$. The normalized logarithm is
$A/D-A^2/(2D^2)+A^3/(3D^3)$, since rank above three vanishes.

Swapping the two hubs and reversing both marked pairs is a weighted graph
automorphism. Thus the local cross-pair matrix has equal diagonal entries
and equal off-diagonal entries. The total matrix has the same form, since
the rank-one logarithm coordinates add across pieces. Each positive-mass
piece and a positive-mass total therefore have both centers equal to
$1/2$.

Let $m$ be the raw sum of the four cross-pair masses, so that the local
mass is $\mu=m/D$. If $m=0$, there is no positive-weight path in the piece
between the two sides. Indeed, a shortest path between the terminal sets
$\{0,1\}$ and $\{2,3\}$ would have no internal terminals and would give
a positive cross-pair mass by itself. The piece factors into subgraphs
on the two sides and any components with no terminal. After normalization
only the factors supported on the marked pairs remain. These preserve the
Rayleigh difference by the cancellation in Titov's section 1. If every
piece has zero cross mass, the constraints factor across the two sides
and the marks are independent. A mark of weight zero has constant
indicator.

The local midpoint test is invariant under reversing either marked
pair. At the midpoint, each of $V_x,V_y$ uses a sum of two $G_i$.
Reversal permutes members of these sums, preserves $H$ and $\kappa$,
and interchanges the two cross matchings, replacing $h$ by $-h$.
The midpoint value of $B$ depends on the four $Q$ and four $G_i$ only
through their sums, and the test uses $h^2$. For each local computation we
may therefore order the spoke pairs separately as $a=b+x,\ c=d+y$ with
$b,x,d,y,t\ge0$. The actual labels in the gluing stay fixed.

## Coefficient certificate

Write $g_i/(4D^2)=G_i$, $H_0/(2D^2)=H$, $h_0/(2D^2)=h$, and
$K/(6D^3)=\kappa$. For a rank-two partition $R$, its logarithm numerator
with denominator $2D^2$ is $2D p_R-[A^2]_R$.
For the all-together partition $U$, the full logarithm numerator
with denominator $6D^3$ is $6D^2p_U-3D[A^2]_U+2[A^3]_U$.
To obtain $K$, add $3D$ times the $\ell_0-\ell_+-\ell_-$
numerator taken with denominator $2D^2$. These are the scalings
implemented in the certificate.

Define the integer polynomials
$$
\begin{aligned}
X &= mD-g_2-g_3, &Y &= mD-g_0-g_1, \\
B_0 &= mD-\sum_i g_i+4H_0, & E &= 2mK+3h_0^2.
\end{aligned}
$$
The two variances are $X/(4D^2),Y/(4D^2)$, and
$B(1/2,1/2)=B_0/(16D^2)$. For $z\ge\mu>0$, put $w=D(z-\mu)$.
Multiplying the midpoint test (2) by $48mD^4(1+z)$ gives
$$
 F+Jw+Lw^2,
 \qquad
 \begin{aligned}
 F &= 3mXY+(D+m)(3m^2B_0-4E), \\
 J &= 3mB_0(D+2m)-4E, \\
 L &= 3mB_0.
 \end{aligned}
$$
Lean verifies the midpoint simplification, the scaling identity,
and the weak and strict implications of the coefficient inequalities.

The Rust replay inspects the $2^9$ subsets of the nine possible edges.
A union of endpoints already connected discards the subset as cyclic.
Every remaining subset contributes its weight monomial to its terminal
partition. The product in the terminal algebra retains a join exactly
when its rank equals the sum of the factor ranks. The program computes
the raw partition masses and the two algebra products, extracts the
scaled logarithm coordinates, and expands $X,Y,B_0,F,J$ using exact
integer arithmetic with overflow checks enabled. It checks every
coefficient in the five variables $b,x,d,y,t$. The five nonzero
coefficient counts are $124,124,89,4345,1876$, all with nonnegative
signs. In $F$, the coefficient of $b^3d^3$ is $1536$, giving
strictness when all spokes are positive. The all-unit cross-check gives
$D=34,\ m=56$ and local test value $1/85$ at $z=\mu$.

## Gluing

Apply Titov's proof of the implication following (2) with
$(z,s,t)=(M,1/2,1/2)$, where $M$ is the total cross mass.
The proof uses the test for each piece only at those arguments.
Here $M\ge\mu_i$, and each tested midpoint and both local variances
satisfy the required inequalities. More explicitly, the total
variances are sums of the nonnegative local variances because all
positive-mass centers coincide. Their product dominates the sum of
the local products. The midpoint value of $B$ and $\kappa$ add.
Completing the square and applying weighted Cauchy–Schwarz gives
$(2+M)C^2+2hC\ge-\sum_i h_i^2/\mu_i$ as in Titov's proof.
Inserting the local tests into (1) now gives $\Delta\ge0$, with
$\Delta>0$ if any local test is strict. The covariance has the
opposite sign for positive marked activities.

Erickson's seven-vertex result covers a single piece. Zhang and Cui
proved a gluing theorem for pieces with hubwise constant activities,
including unequal activities at the two hubs. Their pieces also have
midpoint centers and satisfy the local test at those centers. This lets
one mix the two families in the gluing above. The unrestricted spoke
case and the full forest correlation conjecture remain open.
[Erickson, Chapter 5](https://uwspace.uwaterloo.ca/bitstreams/8ce5ad01-9319-4576-94d0-d74ca6d93f19/download) ·
[Zhang and Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2143)

The [asymmetric extension](PairedAsymmetricPieces.md) allows two
independent increments at one hub when the assembled cross masses
have balanced row and column totals.

## Replay

Run the following with the topic's Lean v4.35.0 environment and the
Mathlib revision checked by the script.

    sh replay.sh PINNED_LAKE_ENV FRESH_WORK_DIR

The replay compiles and independently kernel-checks both Lean modules,
then runs the exact coefficient enumeration from source. The
graph-to-partition and assembly arguments are given in the written
proofs. The new material is available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
