# A two-hub factorization with arbitrary spoke activities

Take distinct hubs \(u,v\), two disjoint marked edges \(01,23\), and eight
possible spokes from \(0,1,2,3\) to the hubs. All activities are nonnegative.
Zero activity deletes an edge. The remaining graph may meet the two marked
pieces only at \(u,v\). It can include the direct hub link.

The six-vertex weighted sign is covered by Erickson's Theorem 5.3.1
and Corollary 5.3.2. Zhang and Cui proved an explicit formula and a
composition test when all four spokes at a hub have the same activity.
Their test permits gluing along all four marked terminals. Here the
spoke activities vary independently and the outside graph attaches at
the hubs. The contribution is the explicit local minor and factorization,
with independent Lean and Rust checks. The two-terminal gluing identity
specializes the known two-sum calculation. [Erickson, Chapter 5](https://uwspace.uwaterloo.ca/bitstreams/8ce5ad01-9319-4576-94d0-d74ca6d93f19/download) · [Zhang and Cui, cyclic two-hub extension](https://github.com/OpenRSI-Foundation/physics-commons/issues/2143) · [Wagner, Theorem 5.8](https://arxiv.org/pdf/math/0602648v1#page=26)

## Local counts

For one marked piece write \((a,b),(c,d)\) for the spoke activities to
\((u,v)\) from its two terminals. Write \(L,P\) for the disconnected and
connected weights with the mark absent. Write \(l,p\) for the same weights
with the mark forced, omitting its own activity.

\[
\begin{aligned}
 L&=(1+a+b)(1+c+d),&
 P&=ab(1+c+d)+cd(1+a+b),\\
 l&=1+a+b+c+d,&
 p&=(a+c)(b+d).
\end{aligned}
\]

With the mark absent, a connection uses both spokes of exactly one
terminal. Choosing both pairs makes a four-cycle. In the disconnected
case each terminal independently chooses no spoke or one spoke. With the mark
forced, choosing two spokes to the same hub makes a triangle. Choosing
one to each hub connects them. These give the four counts. Their local
determinant is
\[
 Lp-lP=(ad-bc)^2+ad(1+a+d)+bc(1+b+c).
\]
It is nonnegative and is positive precisely when \(ad>0\) or \(bc>0\).

## Gluing and sign

Write \(D,C\) for disconnected and connected forest weights of the
remaining graph relative to the hubs. In a union of forests that meet
only at the hubs, at most one piece can connect them. Two pieces that
connect the hubs give paths with disjoint interiors and hence a cycle.
Conversely, a cycle crossing pieces must pass through both hubs and
requires paths from two pieces. Thus two local states \((x,y)\) and
\((w,z)\) combine with weight \(D(xw+yw+xz)+Cxw\).

Write \(M,Q,m,q\) for the second piece's four local counts. The marked
Rayleigh difference \(Z_{10}Z_{01}-Z_{00}Z_{11}\), with both mark weights
suppressed, is
\[
 D^2 (Lp-lP)(Mq-mQ).
\]
The full covariance is the negative of this quantity times the product of
the marked activities over the square of the total forest weight. With
positive marked activities the covariance is strictly negative exactly
when each marked piece admits a crossed pair of positive-weight spokes.
Here \(D\ge1\) from the empty outside forest. Taking uniform activity
\(a\) at hub \(u\) and \(b\) at hub \(v\) recovers Zhang and Cui's
standalone \(4a^2 b^2(1+a+b)^2\) for any direct link weight.

The all-unit graph has raw membership table
\(\bigl[\begin{smallmatrix}270&156\\156&90\end{smallmatrix}\bigr]\).
The Rayleigh difference is \(36\). Both local factors equal \(6\).
The program checks mixed activity assignments and every one of the
\(2^{11}\) attachment and mark choices against a direct cycle check.

The graph decomposition is the written proof above. Lean verifies the
ring identities, weighted sign, strictness and all-unit calculation.
[Lean source](ForestTwoHubOverlap.lean) · [Replay instructions](README.md)

The general conjecture remains open. Extending the arbitrary-spoke model
to mixtures of pieces glued along the four marked terminals requires a
further argument.
