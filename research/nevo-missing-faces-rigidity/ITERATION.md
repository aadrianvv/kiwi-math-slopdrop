# An unbounded gain in the rigidity dimension of flag spheres

Research draft. Proposed proof, pending external review. This uses the square-detection lemma of [the modified $g$-number note](MODIFIED-G.md), §1. It is a strengthening of the same rigidity result, not a separate conjecture.

**Theorem.** Let $\Delta$ be a simplicial $\mathbb F_2$-homology sphere of dimension $d-1$ (including the link conditions), with no missing face of dimension greater than $i$. For any integer $m\ge1$ satisfying
$$
 d>\max\{2^{m+1},\, im+2\},                                  \tag{1}
$$
its graph is generically infinitesimally rigid in $\mathbb R^{d+m}$. In particular, for a flag sphere ($i=1$) and $d\ge5$ one can take
$$
 m=\lfloor\log_2(d-1)\rfloor-1.
$$
For $n=f_0$ this gives
$$
 f_1\ \ge\ (d+m)n-\binom{d+m+1}{2},\qquad
 g_2\ \ge\ m\left(n-d-\frac{m+1}{2}\right).
$$
Thus the additive gain in the coefficient of $n$ is unbounded as $d$ grows. This is weaker than the expected sharp flag edge bound from Gal's conjecture. Compare [Chudnovsky–Nevo, Conjecture 3.1](https://arxiv.org/pdf/2110.14394#page=9) asking for $m=1$, and [Novik–Zheng, Theorem 5.1 and following discussion](https://arxiv.org/pdf/2604.16905) for earlier lower bounds from independent sets, including a result for the broader class of flag normal pseudomanifolds.

## 1. A vanishing range

Over a rational function field of characteristic two, take an Artinian reduction $A$ of the Stanley–Reisner ring by $d$ generic linear parameters, and set
$$
 A_j=A/(\ell_1,\dots,\ell_j),\quad A_0=A,\quad T=(A)_{\text{degree }1}.
$$
Here $T$ means the degree-one piece of the **original** Artinian reduction $A$; we use $(A_j)_p$ for the degree-$p$ piece of a quotient. The $\ell_j$ are further generic linear forms, with jointly independent indeterminate coefficients in the original variables; any extra coefficient variables can always be adjoined. By the face-ring theorem, $A$ is standard graded Gorenstein of socle degree $d$.

Use the Koszul cochain groups
$$
 K^{r,p}(D)=\operatorname{Hom}(\bigwedge^r T,D_p)
$$
for $D=A_j$, keeping $T$ fixed even after some forms are killed. The usual differential $\delta$ increases both indices by one:
$$
 (\delta F)(x_0,\ldots,x_r)=\sum_{v=0}^{r}(-1)^v x_v
 F(x_0,\ldots,\widehat{x_v},\ldots,x_r).
$$
Write $H^{r,p}(D)$ for the corresponding cohomology. Thus $H^{0,p}$ is the degree-$p$ socle, and $H^{1,p}=0$ says any linear map $F:T\to D_p$ satisfying $x F(t)=t F(x)$ is multiplication by a fixed element of $D_{p-1}$.

We have
$$
 H^{r,p}(A)=0\qquad(p<d-i r).                                 \tag{2}
$$
Indeed the Taylor resolution of the Stanley–Reisner ring over the original polynomial ring has shifts at most $(i+1)r$ in homological degree $r$: each is the degree of a least common multiple of $r$ generators of degree at most $i+1$. For clarity the resolution is the complex indexed by subsets of generators, with the usual deletion boundary weighted by the ratios of the corresponding least common multiples; exactness follows in each monomial multidegree by the augmented simplex complex on the generators dividing that monomial, or the degree-zero homological term alone if none divide it. Reducing by the parameters gives a free resolution of $A$ over $\operatorname{Sym}(T)$ with the same shifts. Indeed the parameters are regular on both the polynomial ring and the face ring, so the higher derived tensor groups vanish by the parameter Koszul resolution. Therefore $\operatorname{Tor}_r^{\operatorname{Sym}(T)}(A,K)$ vanishes in internal degrees greater than $(i+1)r$, where $K$ is the coefficient field. By the perfect pairing of $A_p$ with $A_{d-p}$, the cochain complex at $(r,p)$ is dual to the Koszul chain complex at homological degree $r$ in internal degree $d-p+r$. This proves (2).

Here is the lifting rule. If $D'=D/(\ell)$ and multiplication by $\ell$ is injective on $D_{p+1}$, then
$$
 H^{r,p}(D)=H^{r+1,p}(D)=0\ \Longrightarrow\ H^{r,p}(D')=0.
 \tag{3}
$$
Lift a cocycle to $F$ over $D$. Then $\delta F=\ell G$ for $G\in K^{r+1,p}(D)$. Since $\ell\delta G=0$, injectivity implies $\delta G=0$. Hence $G=\delta U$ and $F-\ell U$ is a cocycle, so a coboundary (zero for $r=0$). Reducing gives (3).

## 2. Induction through the extra forms

Put $b_j=2^{m-j}$ for $0\le j\le m$. We claim
$$
 \ell_{j+1}:(A_j)_a\to(A_j)_{a+1}
 \quad\text{is injective for }0\le a\le b_j.                  \tag{4}
$$
For $j=0$ this follows from $2b_0<d$ and the one-form Lefschetz theorem, or directly from [the modified $g$-number note](MODIFIED-G.md), §2.

Assume $1\le j\le m$ and the earlier statements (4). By convexity of $2^{m-j+1}+ij$ in $j$, (1) gives
$$
 2b_j+i j<d
$$
throughout this interval. We obtain
$$
 H^{0,p}(A_{j-1})=H^{1,p}(A_{j-1})=0\qquad(0\le p\le 2b_j).     \tag{5}
$$
In fact, at $A$ the entire range $r\le j$ vanishes by (2). Each passage to $A_1,\ldots,A_{j-1}$ loses at most one value at the top of that range by (3), because when $j\ge2$ every earlier injection needed is available through $b_{j-2}=4b_j\ge2b_j+1$. For $j=1$ no passage is required. A final use of (3), using $b_{j-1}=2b_j$, gives
$$
 H^{0,p}(A_j)=0\qquad(0\le p<2b_j).                           \tag{6}
$$
Thus in $A_j$ a square in degree $2a\le 2b_j$ can vanish only if its root vanishes, by [square detection](MODIFIED-G.md) for the $d+j$ generic forms. This uses the unreduced face ring; it does not require Frobenius purity of $A_j$.

To prove (4), work in $D=A_{j-1}$ and put $\ell=\ell_j$, $z=\ell_{j+1}$. Suppose $z y=\ell w$ for $y,w\in D_a$ and $a\le b_j$. For a constant $z$-direction $x$ differentiate in $D$, which has defining relations independent of $z$. Both $y,w$ may depend on the coefficients. From $zy^2=\ell wy$ we get
$$
 x y^2=\ell C(x),\qquad C(x)=D_x(wy)\in D_{2a}.
$$
Injectivity of $\ell$ in degree $2a$ by (4) at $j-1$ ensures that this extends to a well-defined linear map $C:T\to D_{2a}$. A further derivative in the direction $t$ gives $\ell D_t C(x)=0$ for constant directions, hence $D_t C(x)=0$. Differentiating $zwy=\ell w^2$ first in $x$ and then in $t$ now gives $xC(t)=tC(x)$ in characteristic two. By (5), $C(x)=xv$ for a fixed $v\in D_{2a-1}$, interpreted as zero if $a=0$. Thus $y^2-\ell v$ is in the degree-$2a$ socle of $D$, which is zero by (5). It follows from (6) and square detection that $y$ maps to zero in $A_j$. This completes the induction.

## 3. Passing to real rigidity

For $a=1$, (4) shows that each of the $m+1$ generic additional forms has no linear kernel in the quotient by the previous forms. Hence in the original face ring all linear syzygies on the $d+m+1$ forms are Koszul: remove the last multiplier by subtracting Koszul relations with preceding forms, induct, and use regularity of the first $d$ forms. There are at least $d+m+1$ vertices since the $d+m+1$ forms are independent, also following from (4) at $a=0$.

This rank conclusion passes to characteristic zero. The matrix mapping tuples of linear multipliers to their summed products with the forms, in monomial bases, has entries in the integer polynomial ring on the coefficients. A nonzero minor in characteristic two is nonzero in characteristic zero. The independent obvious Koszul syzygies have the same dimension $\binom{d+m+1}{2}$ in both characteristics, so they still exhaust the kernel.

Now normalize the first form to the sum of the variables by diagonal rescaling and read the $d+m$ other coefficients at vertex $v$ as its generic position $p_v$. If the last $d+m$ multipliers have coefficient vector $u_v$ at that variable, the square terms of a syzygy force the first coefficient to be $-p_v\cdot u_v$. The edge terms give precisely $(p_v-p_w)\cdot(u_v-u_w)=0$. The Koszul solutions are exactly the translations and infinitesimal rotations, as in [the rigidity note](PROOF.md), §4. This proves generic rigidity and the stated edge count.