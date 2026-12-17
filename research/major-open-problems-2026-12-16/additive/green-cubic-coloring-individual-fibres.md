# Every nonempty cubic Boolean fibre has bounded-codimension affine differences

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. A strengthening of the companion [same-colour differences theorem](green-cubic-coloring-affine-differences.md), with the elementary Bogolyubov, alternating-matrix-space and quadratic-phase lemmas proved there. No general cover/colouring conclusion is asserted.

**Theorem.** For each $r\ge0$ there is $C'_r<\infty$ such that, if $f:\mathbb F_2^n\to\mathbb F_2^r$ has Boolean degree at most three in each coordinate, then for **every** $c\in f(\mathbb F_2^n)$, the set $f^{-1}(c)+f^{-1}(c)$ contains an affine subspace of codimension at most $C'_r$.

Thus the qualitative conclusion of [Ben Green's Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) holds for all cubic Boolean colourings with any fixed number of coordinates, indeed for each nonempty colour. The consequence for cubic dispatch covers and graph transversals in Problem 52 follows as in the companion. This is not a bound for unrestricted partitions or covers, and does not assert a linear subspace or the sharp linear codimension two asked for a pair of cubic labels in [Lluis Eriksson, Open Problem 8.2](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/ARR-2026-0RCV4Y668A971V69-v1.pdf).

## 1. Robust cubic bias bound

For a degree at most three Boolean function $g$ on a vector space $V$, write $T_g(u,v,w)=D_uD_vD_wg$ for its alternating trilinear polar, $M_g(b)=T_g(b,\cdot,\cdot)$, and
\[
a(g)=\min\{\operatorname{codim}_V U:\ U\le V,\ T_g|_{U^3}=0\}.
\]
When $T_g|_{U^3}=0$, the restriction of $g$ to any translate of $U$ is of degree at most two: the coefficient of every squarefree cubic monomial in a basis of $U$ equals the third derivative in the associated basis vectors. The quantity $a(g)$ depends only on the cubic polar, is unchanged by translating $g$ or adding a quadratic, and is subadditive under summation by intersecting the two subspaces. For an affine subspace $V'$ of $V$ of codimension $u$, $a(g|_{V'})\ge a(g)-u$, identifying $V'$ with its direction. All these statements are for finite vector spaces, including zero dimension.

**Lemma.** For each $0<\epsilon<1$ there is an integer $A_\epsilon$ such that $a(g)>A_\epsilon$ implies $|\mathbb E_x(-1)^{g(x)}|<\epsilon$.

**Proof.** If the phase has bias at least $\epsilon$ in absolute value, then
\[
\epsilon^2\le(\mathbb E_x(-1)^{g(x)})^2=\mathbb E_b\mathbb E_x(-1)^{D_b g(x)}.
\]
At least a fraction $\epsilon^2/2$ of the shifts have absolute inner bias at least $\epsilon^2/2$ (split the average into those shifts and the rest, using $1$ as an upper bound). Each such shift has quadratic polar rank at most $R_\epsilon=\lceil 2\log_2(2/\epsilon^2)\rceil$, since a quadratic phase of polar rank $q$ has absolute average at most $2^{-q/2}$. Fourier Bogolyubov produces a subspace $L$ of codimension at most $\lceil8\epsilon^{-4}\rceil$ contained in the fourfold sum of those shifts. The forms $M_g(b)$ on $b\in L$ form a linear space of alternating forms of ranks at most $4R_\epsilon$. By the companion's alternating matrix-space lemma, a subspace $Y$ of codimension at most $8R_\epsilon^2$ is simultaneously totally isotropic for them. Hence $T_g=0$ on $(L\cap Y)^3$. Take $A_\epsilon=\lceil8\epsilon^{-4}\rceil+8R_\epsilon^2$. $\square$

The lemma is uniform even under arbitrary quadratic perturbation and gives the needed bound on any affine restriction whose codimension is included in the initial rank gap.

## 2. First rank gap: make low cubic combinations quadratic

Take $r>0$ (the other case is immediate), $g_\lambda=\lambda\cdot f$, and $\epsilon=2^{-2r-1}$. Prescribe numerical constants for the second rank gap. Set $m=2^{2r}-1$, $R_0=0$ and for $0\le i\le m$ set
\[
d_i=m(8R_i^2+R_i),\qquad R_{i+1}=2d_i+8r+2,\qquad d_*=\max_{i\le m} d_i.
\]
For the first gap, put $b_0^*=0$ and $b_{j+1}^*=(m+1)b_j^*+d_*+2r+A_\epsilon+1$ for $0\le j\le m$. Among the $m+1$ disjoint open intervals $(b_j^*,b_{j+1}^*)$, one contains none of the at most $2^r-1$ values $a(g_\lambda)$ with $\lambda\ne0$. Let $B=b_j^*$ and $S=b_{j+1}^*$ for such a gap. The $\lambda$ with $a(g_\lambda)\le B$ form a subspace $E_3$ by subadditivity and $2B<S$; all other $\lambda$ have $a(g_\lambda)\ge S$.

Choose $x_*\in f^{-1}(c)$, translate it to $0$, and intersect the subspaces witnessing $a(g_\lambda)\le B$ for $\lambda\in E_3\setminus\{0\}$. This yields a linear input space $V$ of codimension at most $mB$. From now on restrict the translated $f$ to $V$. Its target fibre $A=\{x\in V:f(x)=c\}$ is nonempty, and $g_\lambda|_V$ is quadratic for $\lambda\in E_3$. For $\lambda\notin E_3$, the phase of $g_\lambda$ after any further affine restriction of codimension at most $d_*+2r$ within $V$, and after adding any quadratic on that affine subspace, has absolute average $<\epsilon$: its cubic rank remains at least $S-mB-d_*-2r>A_\epsilon$.

The target fibre $A$ has density at least $2^{-3r}$ in $V$. Indeed its indicator equals the Boolean polynomial $\prod_{j=1}^r(1+f_j(x)+c_j)$ of degree at most $3r$. A nonzero Boolean polynomial of degree at most $d$ has density at least $2^{-d}$: unless constant, expand in a variable on which it depends and apply induction to the nonzero coefficient polynomial of degree at most $d-1$. Wherever that coefficient is $1$, exactly one of the two extensions has value $1$. Thus the set of safe directions $A+A$ also has density at least $2^{-3r}$, as it contains a translate of $A$.

## 3. Second rank gap: low affine equations with fixed target colour

For $(\lambda,\mu)$ running through $Q=E_3\times\mathbb F_2^r$, define the following quadratic in $x$ for a fixed shift $b\in V$:
\[
P_{\lambda,\mu}(b;x)=g_\lambda(x)+\lambda\cdot c+D_b g_\mu(x).
\]
Its polar is an affine function of the shift,
\[
N_{\lambda,\mu}(b)=\operatorname{polar}(g_\lambda)+M_{g_\mu}(b).
\]
Repeat the rank pigeonhole and invertible-test-fibre construction of companion §2 on the dense safe shifts $A+A$ using the at most $m$ nonzero tests indexed by $Q$. For clarity, for some $i$ there is a subset of safe shifts of density at least $2^{-3r}/[(m+1)2^m]$ on which the low ranks are at most $R=R_i$ and the high ranks are at least $s=R_{i+1}$. The low tests form a subspace $E\le Q$ by rank subadditivity. Testing all high forms on fixed pairs of lists of $s$ vectors works on a $16^{-m}$ fraction of this set, by sampling as in the companion. Since the test entries are affine in $b$, a common-value fibre $F$ is a translate of $W\le V$ of codimension at most $ms^2$, just as for linear entries. All high ranks on $F$ are at least $s$, and the subset $B_F$ of safe shifts with the prescribed low ranks in $F$ has density within $F$ at least $\delta'=2^{-5m-3r}/(m+1)$.

Fix $b_*\in B_F$ and translate $x$ once more inside $V$ so $f(0)=f(b_*)=c$, possible by $b_*\in A+A$. This preserves the direction set, the quadratic polars and the rank pattern. Choose $L\le W$ by Fourier Bogolyubov inside $4(B_F+b_*)$, of codimension at most $\lceil2(\delta')^{-2}\rceil$ in $W$. For $h\in L$, rank subadditivity on the four safe shifts gives
\[
\operatorname{rank} M_{g_\mu}(h)\le4R\qquad((\lambda,\mu)\in E),
\]
since in the sum of four $N_{\lambda,\mu}$ their constant polar terms cancel. Apply the matrix-space lemma for each low pair to $\{M_{g_\mu}(h):h\in L\}$ and also intersect the radical of $N_{\lambda,\mu}(b_*)$. This gives $Y\le V$ of codimension at most $d_i$ on which all low polars $N_{\lambda,\mu}(b_*+h)$ vanish for $h\in L$.

Set $H_0=L\cap Y$. On $y\in Y$ for $h\in H_0$, every low equation $P_{\lambda,\mu}(b_*+h;y)=0$ is affine with constant $c_{\lambda,\mu}(h)=g_\mu(b_*+h)+g_\mu(0)$ and linear part $\ell_{\lambda,\mu,0}+D_hD_y g_\mu(b_*)$. Here $c_{\lambda,\mu}(0)=0$. The displayed difference in the linear part is bilinear in $(h,y)$: both additive defects are $T_{g_\mu}$ evaluated on a direction in $L$ and two directions in $Y$, and zero by the simultaneous isotropy. Moreover the polarization of $c_{\lambda,\mu}$ on $H_0$ is the same bilinear form restricted to $H_0^2$. As in companion §4, cut one hyperplane per nonzero low pair: where the original linear part is nonzero preserve its nonzero evaluation on one $y$; where it is zero, the constant is linear on the kernel of the new linear part and can be extended to $H_0$, where its extended kernel suffices. For every $h$ in the resulting subspace $H\le H_0$, any scalar equation in the low space with zero linear part has zero constant. By annihilator duality, all low equations have a common affine solution set $Y_b\subseteq Y$ for $b=b_*+h$, of codimension at most $2r$ in $Y$. The codimension of $H$ within $H_0$ is at most $m$.

## 4. Positive exact two-point count

For $b=b_*+h$, $h\in H$, average all $2r$ scalar characters over $Y_b$:
\[
\Pr_{x\in Y_b}[f(x)=f(x+b)=c]
=2^{-2r}\sum_{(\lambda,\mu)\in\mathbb F_2^{2r}}
\mathbb E_{x\in Y_b}(-1)^{g_\lambda(x)+\lambda\cdot c+D_b g_\mu(x)}.
\]
If $(\lambda,\mu)\in E$, the phase is identically $1$ by construction. If it is in $Q\setminus E$, its polar rank after restriction to $Y_b$ is at least $s-2(d_i+2r)\ge4r+2$, giving absolute average at most $\epsilon$. For $\lambda\notin E_3$, the added $D_b g_\mu$ is a quadratic, and $Y_b$ has codimension at most $d_*+2r$ within $V$, so its absolute average is $<\epsilon$ by §2. Thus the sum is at least $|E|-(2^{2r}-|E|)\epsilon>0$. This proves $b_*+H\subseteq A+A$. Its codimension in the original space is at most
\[
mB+ms^2+\lceil2(\delta')^{-2}\rceil+d_i+m,
\]
which is bounded in terms of $r$ alone. The restrictions and translations used in the proof never change the ambient shift vector for a pair within the restricted fibre. All rank tests, including their affine constants, were imposed after restriction to $V$, while the high-cubic margin was chosen beforehand to pay for that restriction and the later input-space cuts.

## 5. Priority scope

The low-bias implication in §1 is proved here using elementary matrix compression; it is not credited as a novel cubic bias theorem. There is substantial primary literature on cubic bias versus low rank, e.g. [Haramaty–Shpilka, arXiv:0911.4105](https://arxiv.org/abs/0911.4105) and [Kazhdan–Ziegler, arXiv:1701.02135](https://arxiv.org/abs/1701.02135) (check each characteristic scope before importing a theorem). What matters here is applying the elementary bound *after an affine input restriction and arbitrary quadratic derivative perturbation* in conjunction with a second, shift-specific affine rank gap. Prior searches targeted difference sets of degree-three fibres, rather than high-rank equidistribution in isolation. They have not found the exact all-fibres assertion; this is not a proof of novelty.
