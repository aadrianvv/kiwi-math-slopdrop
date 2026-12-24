# Bounded-codimension affine differences for cubic Boolean colourings

Research draft, 17 December 2026. Self-contained proof. Independent proof audit passed; literature priority remains provisional.

## 1. Statement and scope

**Theorem.** For every nonnegative integer $r$ there is $C_r<\infty$ such that for every $n\ge0$ and every map $f:\mathbb F_2^n\to\mathbb F_2^r$ whose coordinates have squarefree Boolean degree at most three,
\[
D(f)=\{b\in\mathbb F_2^n:\ f(x+b)=f(x)\text{ for at least one }x\in\mathbb F_2^n\}
\]
contains an affine subspace of codimension at most $C_r$. No uniform linear subspace or codimension $r$ conclusion is asserted.

**Additive-complement corollary.** Suppose $A\subseteq\mathbb F_2^n$ and $S\subseteq\mathbb F_2^n$ with $A+S=\mathbb F_2^n$. If $|S|\le2^r$ and the cover has a cubic dispatch map (there are labels $f(x)\in\mathbb F_2^r$ of degree at most three and choices $s(c)\in S$ with $x+s(f(x))\in A$ for every $x$), then $A+A$ contains an affine subspace of codimension at most $C_r$. Indeed, if $f(x)=f(x+b)=c$ then $(x+s(c))+(x+b+s(c))=b$. In particular this applies up to an extra codimension $r$ to every cubic graph transversal $A_f=\{(f(x),x):x\in\mathbb F_2^n\}\subseteq\mathbb F_2^{r+n}$, with complement $S=\mathbb F_2^r\times\{0\}$, since $\{0\}\times D(f)\subseteq A_f+A_f$. The graph-transversal scope also describes every transversal of a linear complement of dimension $r$ after choosing linear coordinates, provided its resulting label function is cubic.

In a partition, $D(f)$ is the union of the same-colour sumsets. It does **not** follow that any single summand contains a coset of bounded codimension. This is a polynomially structured subcase of the qualitative affine conclusion of Green's Problem 52 and a weaker union conclusion related to Problem 53, not a resolution of either problem for arbitrarily given covers or partitions.

**Primary context.** Ben Green's [100 Open Problems, §7, Problems 52–53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) was publicly circulated as a collection since 2018, expanding earlier notes circulated among his students since 2013. The 2025 update to Problem 52 credits Hosseini and Alweiss with counterexamples to the stronger $O(\log |S|)$ bound. Lluis Eriksson's [AIRR preprint v1, Theorem 1.4 and Open Problem 8.2](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/ARR-2026-0RCV4Y668A971V69-v1.pdf) (posted 3 December 2026) gives a sharper **linear codimension two** result for pairs of quadratic labels and asks for that same sharp linear result for pairs of cubic labels. The bounded-codimension **affine** result here applies to any fixed number of cubic labels but does not answer Eriksson's sharper question. The quadratic baseline for unrestricted fixed $r$ already follows by one hyperplane per nonzero scalar test, noted in §6 below. [Jaber–Kumar v1, arXiv:2606.07918](https://arxiv.org/abs/2606.07918) considers distinct Hamming special cases of Green 53. Targeted searches for same-colour differences, cubic polynomial fibres and bounded-codimension affine subspaces found no exact prior for the stated cubic theorem; this is priority remains provisional.

## 2. First reduction: separate low and high ranks on a dense subset

The case $r=0$ is immediate; include $b=0$ in $D(f)$. Write $G=\mathbb F_2^n$, $m=2^r-1$, $\Lambda=\mathbb F_2^r\setminus\{0\}$, and $g_\lambda=\lambda\cdot f$. Write $D_v g(x)=g(x+v)+g(x)$. The third difference
\[
T_\lambda(b,x,y)=D_bD_xD_y g_\lambda(z)
\]
is independent of $z$ and is alternating trilinear. This follows by expanding a squarefree cubic monomial into the six assignments of its coordinate factors to the three increments; lower degrees give zero and any repeated increment gives zero. For fixed $b$, let $M_\lambda(b)=T_\lambda(b,\cdot,\cdot)$, the alternating polar form of the quadratic $D_b g_\lambda$. It is linear in $b$.

Counting ordered pairs of equal-coloured points shows
\[
|D(f)|/|G|\ \ge\ {\mathbb E}_{b,x}1_{\{f(x+b)=f(x)\}}
=\sum_c\Pr(f(x)=c)^2\ \ge\ 2^{-r}.
\]
Define integers $R_0=0$ and, for $0\le j\le m$,
\[
d_j=m(8R_j^2+R_j),\qquad R_{j+1}=2d_j+4r+2.
\]
At each $b$ there are only $m$ ranks under consideration, so at least one of the $m+1$ disjoint open intervals $(R_j,R_{j+1})$ contains no rank. Pigeonhole over $D(f)$ one such index $j$ and one common pattern of low and high ranks, obtaining a subset $B$ of density at least $2^{-r}/[(m+1)2^m]$. Write $R=R_j$ and $s=R_{j+1}$. On $B$, every low form has rank at most $R$ and every high form has rank at least $s$. The low labels together with $0$ form a subspace $E$: for any one $b\in B$, rank subadditivity gives rank at most $2R<s$ for the sum of any two low forms, which cannot be labelled high.

For each high $\lambda$ independently, choose $s$ uniform vectors $u_{\lambda,i}$ and $s$ uniform vectors $v_{\lambda,k}$ of $G$. For fixed $b\in B$, the images $M_\lambda(b)(u_{\lambda,i},\cdot)$ are independent with probability at least $\prod_{i=1}^{s}(1-2^{-i})\ge1/4$. Here $\prod_{i\ge2}(1-2^{-i})\ge1-\sum_{i\ge2}2^{-i}=1/2$. Conditionally on independence the evaluation matrix on the $v_{\lambda,k}$ is a uniform binary $s$ by $s$ matrix, invertible with probability again at least $1/4$. Fix tests whose matrices are all invertible on a subset of $B$ of relative density at least $16^{-m}$. Their entries are linear functions of $b$. The common-value fibres are translates of a fixed subspace $W$ with $\operatorname{codim}_G W\le ms^2$. Among fibres where all test matrices are invertible, choose a fibre $F$ where $B_F=B\cap F$ has relative density at least
\[
\delta=\frac{2^{-5m-r}}{m+1}.
\]
Such a fibre exists by averaging over the equal-size fibres (the contribution of the good fibres to the density in $G$ is at least $\delta$). Every high form has rank at least $s$ throughout $F$, unlike the low ranks which so far are bounded only on $B_F$. The construction also works with no high labels, taking $W=G$.

Fix $b_0\in B_F$. Translate the argument of $f$ so that $f(0)=f(b_0)$, using a collision of $b_0$ guaranteed by $B_F\subseteq D(f)$. This changes neither $D(f)$ nor the forms $M_\lambda$. For $C=B_F+b_0\subseteq W$ of density $\rho\ge\delta$, the elementary Fourier Bogolyubov argument gives a subspace $L\subseteq4C$ of codimension at most $\lceil 2\delta^{-2}\rceil$ within $W$: cut the kernels of the characters with $|\widehat{1_C}(\chi)|^2\ge\rho^3/2$. Parseval bounds their number by $2\rho^{-2}$ and bounds the sum of fourth powers of the other Fourier coefficients by $\rho^4/2$. Consequently $1_C^{*4}(w)\ge\rho^4/2>0$ on $L$, with normalized convolution in $W$. Every $h\in L$ is a sum of four elements of $B_F$ (the four added $b_0$ terms cancel), hence
\[
\operatorname{rank} M_\lambda(h)\le4R\qquad(\lambda\in E,\ h\in L).
\]

## 3. Bounded-rank alternating matrix spaces

For general bounded-rank alternating matrix spaces, see [de Seguins Pazzis, *Affine spaces of symmetric or alternating matrices with bounded rank*](https://www.sciencedirect.com/science/article/pii/S0024379516301252). We use only the following direct isotropy lemma, for which the short proof handles the field with two elements.

**Lemma.** Let $\mathcal M$ be a linear space of alternating bilinear forms on $G$, every member of rank at most $q$. There is $Y\le G$ of codimension at most $q\lfloor q/2\rfloor$ with $A|_{Y\times Y}=0$ for every $A\in\mathcal M$.

**Proof.** Start with $U_0=G$. Whenever some $A_i\in\mathcal M$ does not vanish on $U_{i-1}\times U_{i-1}$, choose $u_i,v_i\in U_{i-1}$ with $A_i(u_i,v_i)=1$ and let $U_i=U_{i-1}\cap\operatorname{rad} A_i$. If $t$ pairs have been chosen, choose $\epsilon_i\in\mathbb F_2$ in decreasing order of $i$ so that $A=\sum_i\epsilon_i A_i$ is nonsingular on the ordered list of $2t$ selected vectors. Specifically, each earlier $A_i$ vanishes on all rows and columns belonging to pairs with index $>i$. After the block on later pairs has been made invertible, take its Schur complement on pair $i$. This is an alternating $2$ by $2$ matrix (restrict to the vectors corrected to be orthogonal to the nonsingular block), whose off-diagonal entry is toggled by $\epsilon_i$. Make that entry $1$. Earlier choices cannot affect this new invertible block. A nonsingular pullback on the list implies rank at least $2t$, even without assuming beforehand the list is independent. Thus the procedure stops by $t=\lfloor q/2\rfloor$, and every intersection with a radical cost at most $q$ codimension. $\square$

For each low $\lambda$, apply the lemma to $\{M_\lambda(h):h\in L\}$ with $q=4R$, and also intersect with $\operatorname{rad} M_\lambda(b_0)$, at cost at most $R$. Intersect over all the low labels. The resulting $Y\le G$ has $\operatorname{codim}_G Y\le m(8R^2+R)=d_j$ and
\[
T_\lambda(b_0+h,\cdot,\cdot)|_{Y^2}=0
\qquad(\lambda\in E,\ h\in L).
\]
Importantly the **input** space $Y$ is a subspace of the full $G$ and does not pay the (possibly very large) codimension of $L$. Only the shift directions will be intersected with $L$.

## 4. Repair every low scalar affine equation simultaneously

Set $H_0=L\cap Y$. For $h\in H_0$, the low equation on $y\in Y$ has form
\[
D_{b_0+h}g_\lambda(y)=c_\lambda(h)+\ell_{\lambda,h}(y),\qquad
c_\lambda(h)=g_\lambda(b_0+h)+g_\lambda(0),
\]
where $\ell_{\lambda,h}$ is linear and $c_\lambda(0)=0$. Moreover
\[
\ell_{\lambda,h}(y)=\ell_{\lambda,0}(y)+B_\lambda(h,y),
\qquad B_\lambda(h,y)=D_hD_y g_\lambda(b_0).
\]
The map $B_\lambda$ is bilinear on $H_0\times Y$: the defect of additivity in either variable is a third derivative with one argument in $H_0\subseteq L$ and the other two in $Y$, hence zero by §3. Also
\[
c_\lambda(h+h')+c_\lambda(h)+c_\lambda(h')=B_\lambda(h,h')
\quad(h,h'\in H_0).
\]
This follows directly by expanding the second difference and using $g_\lambda(0)=g_\lambda(b_0)$.

For each nonzero $\lambda\in E$ impose at most one linear equation on $h$:
* If $\ell_{\lambda,0}\ne0$, take $y_\lambda\in Y$ where $\ell_{\lambda,0}(y_\lambda)=1$ and impose $B_\lambda(h,y_\lambda)=0$. The linear part then cannot vanish.
* If $\ell_{\lambda,0}=0$, on the subspace $K_\lambda=\{h:B_\lambda(h,Y)=0\}$ the displayed identity makes $c_\lambda$ linear. Extend that linear functional to $H_0$ and impose its zero. If $\ell_{\lambda,h}=0$ then $h\in K_\lambda$ and the constant is zero.

Write $H$ for the intersection of these cuts. On $H$, for every low label, a zero linear part implies a zero constant. This is precisely the consistency criterion for the simultaneous equations indexed by $E$: the linear map $Y\to E^*$ with pairings $\ell_{\lambda,h}(y)$ has annihilator consisting of those $\lambda$ with zero linear part, and the constant vector pairs to zero with that annihilator. Thus for $b=b_0+h$ the low equations have an affine solution set $Y_b\subseteq Y$ of codimension at most $r$ within $Y$.

## 5. High scalar equations cannot remove all low solutions

Every $b=b_0+h$, $h\in H$, lies in $F$, so its high forms have full-space rank at least $s$. Restriction of a bilinear form to a subspace of codimension $a$ loses at most $2a$ rank (delete $a$ rows and corresponding columns in an adapted basis). Thus, on the direction space of $Y_b$, each high quadratic has polar rank at least
\[
s-2(d_j+r)\ \ge\ 2r+2.
\]
A quadratic Boolean function of polar rank $q$ has absolute average phase at most $2^{-q/2}$: square the average, difference over a uniform shift, and use that the average of a nonzero linear phase is zero, leaving only shifts in the polar radical of fraction $2^{-q}$.

Using all scalar characters of the target and averaging over $Y_b$ gives
\[
\Pr_{y\in Y_b}\big[D_b f(y)=0\big]
=2^{-r}\left(|E|+\sum_{\lambda\notin E}\mathbb E_{y\in Y_b}(-1)^{D_b g_\lambda(y)}\right)>0,
\]
because the total absolute contribution from the high labels is smaller than $1/2$ and $|E|\ge1$. Therefore $b_0+H\subseteq D(f)$, with the dimension-free bound
\[
C_r=\max_{0\le j\le m}\left(mR_{j+1}^2+\lceil2\delta^{-2}\rceil+d_j+m\right).
\]
The cuts were constructed intrinsically and need no lower bound on $n$; if $n<C_r$ the codimension statement is still literally valid.

## 6. Elementary quadratic comparison and limitation

For degree at most two, $D_b g_\lambda(x)$ is affine in $x$ with polar-linear part given by the bilinear polar form of $g_\lambda$ evaluated at $(b,x)$. On the radical in the $b$ variable the constant term $g_\lambda(b)+g_\lambda(0)$ is a linear function of $b$. Extend each of these radical functionals to $G$ and cut its kernel. The $m$ cuts guarantee that whenever an equation in $x$ has zero linear part its constant is zero, so the resulting **linear** space is contained in $D(f)$ by the same annihilator argument as in §4. In degree three the new issue is that quadratic scalar equations in $x$ need not obey that affine consistency criterion. Here §2–§5 solve it using a dense set of known safe shifts, a gap in polar ranks, a compression for the low ranks and a uniform Gauss estimate for the high ones.
