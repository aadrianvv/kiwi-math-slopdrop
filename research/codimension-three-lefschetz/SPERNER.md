# Consequences for the Sperner number and initial degree

Research companion, pending external review. These are consequences of [SMALL-RISE](SMALL-RISE.md) and [EVEN-CENTER](EVEN-CENTER.md), not separate resolutions of the unrestricted weak Lefschetz problem.

Let $A=K[x,y,z]/I$ be standard graded Artinian Gorenstein of embedding dimension three in characteristic zero, with socle degree $e$, Hilbert function $h$, Sperner number $s(A)=\max_i h_i$ and initial degree $\alpha=\min\{i:I_i\ne0\}$.

**Corollary.** Either hypothesis in the appropriate row suffices for weak Lefschetz:
$$
\begin{array}{c|c|c}
 &\text{Sperner number}&\text{initial degree}\\ \hline
 e=2d-1 & s(A)\le4d-7=2e-5 &\alpha\le3\\
 e=2d & s(A)\le5d-9=5e/2-9 &\alpha\le4 .
\end{array}
$$
In the low degrees a numerical bound may be vacuous; no assertion of optimality is made.

**Proof.** By [Stanley's SI-sequence theorem](https://arxiv.org/abs/math/0411231), $g_i=h_i-h_{i-1}$ for $0\le i\le\lfloor e/2\rfloor$ ($h_{-1}=0$) is the Hilbert function through these degrees of a standard graded quotient in two variables. It initially has values $i+1$, is at most $\alpha$ everywhere, and is nonincreasing after the first strict deficit from $i+1$. Indeed the first deficit occurs at $\alpha$ if this lies within the range. In two variables the multiples of any nonzero $r$-dimensional space in a fixed degree by the two variables together have span of dimension at least $r+1$, as seen from leading monomials. In particular $g_j\ge k$ implies $j\ge k-1$ and $g_i\ge\min(i+1,k)$ for all $i\le j$.

Odd-socle failure would require $g_{d-1}\ge4$ by SMALL-RISE. Thus $d\ge4$, $\alpha\ge4$ and
$$
 s(A)=h_{d-1}\ge \sum_{i=0}^{d-1}\min(i+1,4)=4d-6.
$$
Even-socle failure would require $g_{d-1}\ge5$ by SMALL-RISE and $g_d\ge2$ by EVEN-CENTER and the known [three-peak result](https://arxiv.org/abs/2608.27232). Thus $d\ge5$, $\alpha\ge5$ and
$$
 s(A)=h_d\ge 2+\sum_{i=0}^{d-1}\min(i+1,5)=5d-8.
$$
This proves both rows.

**Comparison.** [Boij–Migliore–Miró-Roig–Nagel](https://arxiv.org/abs/2406.17943) prove the $s(A)\le e+1$ criterion in **arbitrary codimension**, sharp in that generality. Our larger eventual cutoffs concern only codimension three. [Migliore–Zanello](https://arxiv.org/pdf/0803.3413#page=6) prove weak Lefschetz for $\alpha\le2$ (Corollary 3.2), and also under $h_j\le3j-1$ for some $3\le j\le e/2-1$ (Theorem 3.6).

For concrete scope beyond those numerical conditions, take $d\ge7$. In odd degree prescribe $g_i=\min(i+1,3)$ through $d-1$, in even degree prescribe $g_i=\min(i+1,4)$ through $d$, then recover $h$ by summation and reflection. These are realizable: the initial differences come from a binary quotient by a cube or a fourth power, truncated after the indicated range, so apply the SI-sequence theorem. Their maxima are respectively $3d-3$ and $4d-2$, within the table but greater than $e+1$. In the earlier half $h_j$ equals $3j$ or $4j-2$ for $j\ge3$, respectively. The odd case has two peaks and the even case one. These examples compare criteria on entire Hilbert functions, not the prior status of individual algebras with those functions.
