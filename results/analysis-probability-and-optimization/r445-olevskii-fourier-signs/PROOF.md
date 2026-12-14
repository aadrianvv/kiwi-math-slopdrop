# Real signs for prescribed Fourier moduli: Olevskiĭ's question

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r445.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with $dm=dt/(2\pi)$. All supremum norms are on $\mathbb T$.

**Theorem 1.** If $d_1\ge d_2\ge\cdots\ge0$ and $\sum_{n\ge1}d_n^2<\infty$, there are **real signs** $\varepsilon_n\in\{-1,1\}$ for which
$$
\sum_{n\ge1}\varepsilon_n d_ne^{int}
$$
converges uniformly. In fact one may prescribe *any* complex phases $z_n$, $|z_n|=1$, before signing, with the simultaneous estimates
$$
\left\|\sum_{n=k}^l\varepsilon_n z_nd_n e^{int}\right\|_\infty
\le C\left(\sum_{n\ge k}d_n^2\right)^{1/2}
\qquad(1\le k\le l).
\tag{1}
$$
Here and throughout, $C$ denotes an absolute constant which can change from line to line. Taking $l\to\infty$ and using Parseval gives the reverse inequality for the whole tail with constant $1$. The square-summability condition is necessary even for continuous realization, by Parseval. Taking real or imaginary parts gives the corresponding cosine and sine assertions. An extra constant term causes no problem.

**Question and credit.** [A. M. Olevskiĭ, *Modifications of functions and Fourier series*, Russian Math. Surveys 40:3 (1985), §6, item 1, p.217](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=37) ([journal record](https://www.mathnet.ru/eng/rm2650), [Russian p.188](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&option_lang=rus&paperid=2650&what=fullt#page=32)) records the arbitrary-unimodular-multiplier theorem of [H. Fiedler, W. Jurkat and O. Körner, *On Salem's problem for Fourier and Dirichlet series*, Period. Math. Hungar. 8 (1977), 229–242](https://doi.org/10.1007/BF02018406) and explicitly raises the restriction to multipliers $\pm1$. This is distinct from the coefficient **majorization** theorem of de Leeuw, Katznelson and Kahane (1977) and its uniform-convergence refinement discussed in the same paragraph: here every modulus is exact. We answer the sign question in the stronger uniform-convergence form, in natural order. Our argument combines classical entropy partial coloring with a variable mesh and an inverse-power potential. Neither the partial coloring method nor the arbitrary-phase result is claimed as new.

The intermediate result is useful without monotonicity. Write $I_N=[N,2N)\cap\mathbb Z$ for dyadic $N=1,2,4,\ldots$ and
$$
E(a)^2=\sum_{N\ {\rm dyadic}} N\max_{n\in I_N}|a_n|^2.
$$

**Theorem 2.** Every complex sequence $a=(a_n)_{n\ge1}$ with $E(a)<\infty$ admits signs with $\sum\varepsilon_na_ne^{int}$ uniformly convergent and all prefix norms bounded by $CE(a)$.

The challenge is to take a square sum, not a sum, of the individual dyadic costs. To do this, keep the previously signed polynomial $F$ in the open unit disk, after one initial scaling. Put $B=1-|F|^2$. We sign a new block to make it pointwise small compared with $B$; a single common sign for that block then keeps the increase in $\int B^{-9}\,dm$ quadratic in its cost. Boundedness of this integral makes the more stringent signing problem affordable at the next scale.

## 1. Partial coloring

We give the entropy argument (in the tradition of J. Spencer, *Six standard deviations suffice*, Trans. Amer. Math. Soc. 289 (1985), 679–706) in the needed form.

For finitely many real rows $r$ on $M\ge1$ coordinates with tolerances $D_r>0$, suppose
$$
\sum_r(\|r\|_2/D_r)^8\le c M
\tag{2}
$$
for a sufficiently small absolute $c>0$. There is an $x\in\{-1,0,1\}^M$ with at least $M/4$ nonzeros and $|\langle r,x\rangle|\le D_r$ for every row.

Indeed, let $\sigma$ be uniform on $\{-1,1\}^M$ and round $\langle r,\sigma\rangle/(2D_r)$ to the nearest integer $Y_r$, breaking ties consistently. Ignore zero rows and write $T=D_r/\|r\|_2$. The base-two entropy obeys
$$
H(Y_r)\le C T^{-8}.
$$
For details, comparison to the probability on $\mathbb Z$ proportional to $e^{-a|j|}$ gives
$$
H(Y_r)\log 2\le \log\left(\sum_{j\in\mathbb Z}e^{-a|j|}\right)+a\,\mathbb E|Y_r|
$$
by nonnegativity of relative entropy. If $T\le1$, use $a=1$ and $\mathbb E|Y_r|\le 1/2+1/(2T)$. If $T\ge1$, the bound $\cosh u\le e^{u^2/2}$ and the exponential moment estimate for independent signs give
$$
\Pr(|Y_r|\ge j)\le 2\exp(-(2j-1)^2T^2/2)\quad(j\ge1).
$$
Summing and taking $a=T^2/4$ bounds the entropy by $C(1+T^2)e^{-T^2/4}\le C'T^{-8}$.

By subadditivity and (2), the joint entropy is at most $CcM$. Some fiber thus contains at least $2^{(1-Cc)M}$ sign vectors. For small $c$ this exceeds $2^{h(1/4)M}$, where $h$ is binary entropy, an upper bound on a Hamming ball of radius $\lfloor M/4\rfloor$ by the binomial theorem. Two members have distance greater than $M/4$; half their difference gives the required $x$.

## 2. A mesh adapted to the remaining margin

Let $F$ be an analytic trigonometric polynomial of degree $<N$ such that
$$
B=1-|F|^2>0,\qquad \int B^{-9}\,dm\le2.
\tag{3}
$$
There is a finite mesh $\mathcal G$ with
$$
\sum_{s\in\mathcal G}B(s)^{-8}\le C N,
\qquad
\max_{s\in\mathcal G}\frac{|Q(s)|}{B(s)}\le L
\ \Longrightarrow\
|Q(t)|\le C L B(t)\quad(t\in\mathbb T)
\tag{4}
$$
for every analytic polynomial $Q$ of degree $<2N$.

Indeed $\|Q'\|_\infty\le C_0 N\|Q\|_\infty$ for an absolute $C_0$: apply Cauchy's derivative estimate on disks of radius $1/N$ about points of the unit circle, bounding the polynomial on $|z|\le1+1/N$ by $(1+1/N)^{2N}\|Q\|_\infty$ via the maximum principle and the reciprocal polynomial. Thus $B$ is $2C_0 N$-Lipschitz. Fix a sufficiently small absolute $\eta>0$ and take a maximal disjoint system of arcs centered at $s$ with radii $\eta B(s)/N$. This is finite since for this individual polynomial $\min B>0$; no uniform positive lower bound is needed.

Throughout each selected arc $B(t)\asymp B(s)$, so integration on the disjoint arcs bounds $\sum_s B(s)^{-8}$ by $C N\int B^{-9}\,dm$. Every $t$ has its arc intersecting a selected one (or is a selected center), whence
$$
\operatorname{dist}(s,t)\le\eta(B(s)+B(t))/N.
$$
The Lipschitz estimate gives $B(t)/B(s)\in[1/2,2]$ for small enough $\eta$. First use $\operatorname{dist}(s,t)\le2\eta/N$ to obtain
$\|Q\|_\infty\le L+2 C_0\eta\|Q\|_\infty\le 2L$
after absorption. Then use $\operatorname{dist}(s,t)\le3\eta B(t)/N$ and the same derivative bound to obtain (4).

## 3. Signing one block

For dyadic $N$, let $F,B$ satisfy (3) and $|b_n|\le1$ on $I_N$. There are signs such that **every prefix** $J$ of $I_N$ satisfies
$$
\left|\sum_{n\in J}\varepsilon_n b_ne^{int}\right|\le C\sqrt N B(t)
\qquad(t\in\mathbb T).
\tag{5}
$$

Subdivide $I_N$ by repeated bisection down to singletons. At relative length $v=2^{-j}$ there are $1/v$ disjoint blocks $D$, each with $Nv$ indices. At a partial coloring step let $M$ coordinates be still unassigned and put $u=M/N$. On the live coordinates use the real and imaginary rows of
$$
(\mathbf1_D(n)b_ne^{ins})_n
\quad(s\in\mathcal G,\ D\text{ any subdivision block, including } I_N)
$$
with tolerances $K\sqrt N\,u^{1/16}v^{1/16}B(s)$. Each row norm is at most $\sqrt{N\min(u,v)}\le\sqrt N(uv)^{1/4}$. Consequently the sum in (2) is at most
$$
2K^{-8}\left(\sum_{s\in\mathcal G} B(s)^{-8}\right)
u^{3/2}\sum_v v^{1/2}\le C K^{-8} N u^{3/2}\le C K^{-8}M.
$$
Here $v$ ranges over powers of two from $1/N$ to $1$. Fix $K$ large enough, color at least a quarter of the live coordinates, and iterate on the rest. The $u^{1/16}$ sum is bounded by a fixed geometric series. Thus at each mesh point the final signed block $D$ has modulus at most $C\sqrt N v^{1/16}B(s)$. By (4) the same estimate with a new constant holds everywhere. A prefix is a disjoint union of at most one such block per length, and $\sum_v v^{1/16}$ is bounded, proving (5).

## 4. The potential and the finite prefix bound

First assume $a$ has finite support. The zero sequence is trivial. Divide the coefficients by $A E(a)$, with a sufficiently large absolute $A$, and write
$$
w_N=\frac{\sqrt N\max_{n\in I_N}|a_n|}{A E(a)},\qquad
\sum_N w_N^2=A^{-2}.
$$
Process the blocks in increasing order, starting at $F=0$. At the beginning of block $I_N$ the scaled signed polynomial so far has degree $<N$. Assuming (3), use (5) on the block divided by its maximum modulus, then rescale: the new scaled signed polynomial $P$ on $I_N$ and each prefix of it have pointwise modulus at most $C_1w_N B(t)$. Skip zero blocks.

For the two choices of the common block sign,
$$
1-|F\pm P|^2=B(1-\alpha\mp\beta),\quad
\alpha=|P|^2/B\le C_1^2 w_N^2,\quad
\beta=2\operatorname{Re}(\overline F P)/B,\quad
|\beta|\le2C_1w_N .
$$
As $w_N\le1/A$, choose $A$ large enough that $\alpha+|\beta|\le1/2$. Both choices stay strictly in the disk. Taylor's inequality $(1-x)^{-9}\le1+9x+C x^2$ on $[-1/2,1/2]$ gives
$$
\frac{(1-\alpha-\beta)^{-9}+(1-\alpha+\beta)^{-9}}{2}
\le1+C_2 w_N^2 .
$$
After multiplying by $B^{-9}$ and integrating, choose **one** common sign whose new potential is at most $(1+C_2 w_N^2)\int B^{-9}\,dm$. At every block end this yields an upper bound $\exp(C_2/A^2)\le2$, increasing $A$ once for all if necessary. This closes the induction without assuming a lower bound on the margin independent of the block. Every intermediate prefix is bounded by $1+C_1/A$ in the scaled norm by (5). Undoing the scaling proves the finite prefix estimate $C E(a)$.

## 5. Passing to infinite series and the tail estimate

For Theorem 2, partition into successive finite chunks of whole dyadic blocks, at each stage taking enough to leave at most half the previous remaining envelope norm. If the remaining coefficients are zero, finish with arbitrary signs. On each chunk, keep original frequencies and extend the coefficients by zero outside it. Restart the finite prefix argument independently. The prefix bounds are then summable over chunks. Any interval inside a chunk is a difference of two prefixes, so this gives uniform convergence and the claimed norm estimate.

For Theorem 1 a finite monotone list $d_1,\ldots,d_m$, with zeros appended, satisfies
$$
E((z_nd_n)_n)^2
\le d_1^2+2\sum_{n\ge1}d_n^2,
$$
since for $N\ge2$ the preceding block $I_{N/2}$ contributes at least $Nd_N^2/2$ to the square sum. Thus the finite prefix estimate costs only the square norm of the list. The same is true for **any finite consecutive piece**, by reindexing that piece from $1$ and multiplying its polynomial by a common exponential.

Write $T(k)=(\sum_{n\ge k}d_n^2)^{1/2}$. Starting with $s_1=1$, choose $s_{j+1}>s_j$ **least** with $T(s_{j+1})\le T(s_j)/2$, stopping on reaching zero. Sign each finite piece $[s_j,s_{j+1})$ using the reindexed bound, so its prefixes cost at most $C T(s_j)$. For $k$ in that piece, minimality gives $T(k)>T(s_j)/2$ even when the last coefficient of the piece accounts for a large drop. Hence an interval starting at $k$ costs at most
$$
2C T(s_j)+C\sum_{i>j}T(s_i)\le 3C T(s_j)\le6C T(k).
$$
Zero tails are harmless. This proves (1), and the uniform Cauchy criterion completes the proof.
