# Character separation versus positive-definite separation

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r216.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## Statement

**Theorem.** Fix a real normed space $X$ of dimension $n\ge1$. We prove
$$
\boxed{\displaystyle \operatorname{wp}(X)\ge \frac1\pi\sqrt{\frac{3(n+1)}{2}}.}
\tag{1}
$$
This answers the conjecture of [Banaszczyk and Stegliński, *Studia Math.* **237** (2017), p. 66, following Theorem 2.4](https://www.impan.pl/shop/en/publication/transaction/download/product/92041#page=10). Their general argument there yields $c\sqrt{\log n}$. The order in (1) cannot be increased uniformly, by their Euclidean upper bound. The witness below uses a full lattice, an element of order two modulo it and a mixture of $n$ characters.

## Prior work and the finite-dimensional companion

[Theorem 2.4 of the same paper](https://www.impan.pl/shop/en/publication/transaction/download/product/92041#page=9) already determines the order of $\operatorname{wp}(\ell_p^n)$ for every $p$. The point of (1) is that it works for **all norms**, not just for these spaces. We do not claim that the displayed numerical constant is best possible.

For comparison, Sections 3–4 give a uniform estimate of their **other** ratio for all $\ell_p^n$:
$$
\boxed{\displaystyle
\operatorname{ps}(\ell_p^n)\asymp n^{\max(1/2,\,1/p)}
\qquad(1\le p\le\infty),}
\tag{2}
$$
with absolute constants, using $1/\infty=0$. Their [Theorem 3.1](https://www.impan.pl/shop/en/publication/transaction/download/product/92041#page=10) gives $\operatorname{ps}(X)\ge c\sqrt n$ for all spaces. Their [Theorem 3.4](https://www.impan.pl/shop/en/publication/transaction/download/product/92041#page=11) gives the following upper bounds:

* $(7/5)n^{1/p}$ for $1\le p\le2$;
* $2\sqrt{pn}$ for $2<p<\infty$;
* $\sqrt{n(3+\log n)}$ for $p=\infty$.

Thus the order for each fixed $2\le p<\infty$ was already known. Section 3 supplies the matching lower bound below two via a code quotient, a technique also used by [Khot and Naor, §3](https://web.math.princeton.edu/~naor/homepage%20files/nonembed-final-new.pdf#page=8) for metric distortion. Section 4 removes the high-$p$ dependence and includes $p=\infty$. Its conditional Fourier argument is the same as in *Linear lattice transference for zonoids and their polars*, §3, included here to make (2) self-contained relative to the cited estimates. It is not a further independent result. Compare [Olevskii and Ulanovskii, Example 5.2 and Lemma 5.1](https://arxiv.org/pdf/1304.0648#page=22) for the product Fourier construction.

The main theorem (1) needs neither of the companion arguments. Nothing here concerns the classification of operators between infinite-dimensional sequence spaces.

## 1. Definitions

We use the [2017 paper's conventions, pp. 58–59](https://doi.org/10.4064/sm8559-10-2016). For a closed additive subgroup $H$ and $a\notin H$, $d_X(a,H)$ is the norm distance, and the weak distance is
$$
\operatorname{wd}_X(a,H)
=\sup_{0\ne f\in H^*}\frac{d(f(a),\mathbb Z)}{\|f\|_{X^*}},
\qquad H^*=\{f\in X^*:f(H)\subset\mathbb Z\}.
$$
This is half the largest width of an open plank centered at $a$ missing $H$. The numerator measures distance to the nearest integer, not the absolute value of the phase. Indeed a dense image $f(H)$ gives no such plank; a nonzero discrete image can be rescaled to $\mathbb Z$. For $f(H)=0$ one may scale to have $|f(a)|\le1/2$.

For a continuous positive-definite function $\varphi:X\to\mathbb C$, $\varphi(0)=1$, define
$$
r_X(\varphi)=\sup\{r>0:\operatorname{Re}\varphi(x)\ge5/6
\text{ for all }\|x\|_X\le r\},\qquad
\operatorname{pd}_X(a,H)=3\sup_{\varphi} r_X(\varphi)
$$
where $\varphi|_H=1$ and $\operatorname{Re}\varphi(a)\le1/6$. By Bochner's theorem such normalized functions are precisely probability mixtures of the characters $e(f(x))$, $e(t)=\exp(2\pi i t)$. The condition $\varphi|_H=1$ forces the representing probability to be supported on $H^*$: take a countable dense subset of $H$, using that a unit complex random variable of mean one equals one almost surely, and then continuity. Thus $\varphi$ is $H$-periodic, so an admissible radius cannot exceed $d_X(a,H)$.

For clarity, the denominators in the ratios below are positive. A frequency $f\in H^*$ with $f(a)\notin\mathbb Z$ exists by the elementary structure of closed subgroups of real vector spaces: modulo the largest linear subspace contained in $H$, the remaining subgroup is a lattice in its span. One can use a dual lattice coordinate if the image of $a$ is in that span and otherwise a functional vanishing on that span with value $1/2$ at the image of $a$. Taking $k=\lceil1/(4d(f(a),\mathbb Z))\rceil$ gives $d(kf(a),\mathbb Z)\in[1/4,1/2]$. The character $e(kf)$ is then admissible with positive radius by continuity.

Finally $\operatorname{wp}(X)$ and $\operatorname{ps}(X)$ are the suprema over $H,a$ of $\operatorname{pd}_X/\operatorname{wd}_X$ and $d_X/\operatorname{pd}_X$, respectively. Linear changes of coordinates transporting the norm and all data leave these distances unchanged. If $m\|\cdot\|_X\le\|\cdot\|'\le M\|\cdot\|_X$, each of the three distances changes by a factor in $[m,M]$, from norm comparison, reversed dual norm comparison and ball containment. Dilation $(a,H)\mapsto(ta,tH)$ multiplies all three distances by $t>0$.

## 2. The conjecture: use Gram–Schmidt heights as character scales

Choose Euclidean coordinates in which the minimum-volume ellipsoid containing the unit ball $K$ of $X$ is $B_2$. To see existence in arbitrary starting coordinates, maximize $\det T$ over positive semidefinite $T$ satisfying $x^tTx\le1$ on $K$. Since $K$ contains a small Euclidean ball and is bounded, the feasible set is compact and contains a positive definite matrix. A maximizer gives the desired ellipsoid. By the symmetric John decomposition in circumscribed form, there are contact vectors $u_j\in K\cap\partial B_2$ and positive weights with
$$
\sum_j c_j u_j u_j^t=I,\qquad \sum_j c_j=n .
$$
For completeness, the first identity follows by separation if necessary: if $I$ were outside the closed cone of the contact matrices (closed since the generating set is compact of trace one), there would be a symmetric $A$ with positive trace and $u^tAu\le0$ at every contact. Subtracting a small positive multiple of $I$ makes these inequalities strict while keeping positive trace. Compactness then gives $x^t(I+\epsilon A)x\le1$ throughout $K$ for all sufficiently small $\epsilon>0$, while $\det(I+\epsilon A)>1$, a contradiction.

Use the standard Dvoretzky–Rogers selection argument. After choosing $i-1$ independent contacts let $P$ project orthogonally off their span. Then
$$
\sum_j c_j|Pu_j|^2=\operatorname{tr}P=n-i+1 .
$$
Pick the next contact $x_i$ with $h_i=|Px_i|\ge\sqrt{(n-i+1)/n}$ and put $e_i=Px_i/h_i$. Thus $(e_i)$ is orthonormal and $x_i$ lies in the span of $e_1,\ldots,e_i$.

Set
$$
y_i(x)=\frac{\langle e_i,x\rangle}{h_i},\qquad
H=\bigoplus_{i=1}^n\mathbb Z h_i e_i,\qquad
a=\frac12\sum_i h_i e_i .
$$
Then $H$ is a full lattice, $a\notin H$, $2a\in H$ and $H^*=\sum_i\mathbb Z y_i$. For $f=\sum k_i y_i\ne0$ let $j$ be the **first** index with $k_j\ne0$. All terms after $j$ vanish on $x_j$, so $f(x_j)=k_j$. Since $x_j\in K$, $\|f\|_{X^*}\ge1$ and $\operatorname{wd}_X(a,H)\le1/2$.

Write $s=\sum h_i^2\ge(n+1)/2$. The positive-definite function
$$
\varphi(x)=\frac1s\sum_i h_i^2 e(y_i(x))
$$
equals one on $H$ and $-1$ at $a$. Since $K\subset B_2$,
$$
\operatorname{Re}\varphi(x)
\ge 1-\frac{2\pi^2}{s}\sum_i h_i^2 y_i(x)^2
=1-\frac{2\pi^2}{s}|x|^2
\ge 1-\frac{2\pi^2}{s}\|x\|_X^2.
$$
Thus $\operatorname{pd}_X(a,H)\ge3\sqrt{s/(12\pi^2)}$. Dividing by the weak-distance upper bound gives $\operatorname{wp}(X)\ge \sqrt{3s}/\pi$, hence (1). $\square$

## 3. Companion: the lower bound for $\operatorname{ps}$ when $1\le p\le2$

Fix a small absolute $\delta>0$ with binary entropy $H_2(\delta)<1/4$, for instance $\delta=1/64$. For all sufficiently large $n$ there is a binary linear code $C\subset\mathbb F_2^n$ of dimension $\lfloor n/2\rfloor$ such that
* every nonzero word in $C^\perp$ has Hamming weight at least $\delta n$;
* some $a\in\{0,1\}^n$ has Hamming distance at least $\delta n$ from $C$.

Indeed there are at most $2^{n H_2(\delta)}$ binary words of weight at most $\delta n$, by the binomial theorem with weight $\delta/(1-\delta)$. For uniform $C$, a fixed nonzero word belongs to $C^\perp$ with probability $(2^{n-\lfloor n/2\rfloor}-1)/(2^n-1)$, so the first property holds by a union bound. The second follows for every such $C$ by counting the union of Hamming balls about its codewords.

Take $H=\{z\in\mathbb Z^n:z\bmod2\in C\}$. Then
$$
d_p(a,H)\ge(\delta n)^{1/p},\qquad
H^*=\{z/2:z\in\mathbb Z^n,\ z\bmod2\in C^\perp\}.
$$
The dual formula follows by testing $2\mathbb Z^n\subset H$ and then reducing the pairing modulo two. For an admissible $\varphi$, write $\varphi(x)=\mathbb E e(\langle W,x\rangle)$ with $W\in H^*$ almost surely. At $a$, every character takes a value $\pm1$, so
$$
\mathbb P\{e(\langle W,a\rangle)=-1\}\ge5/12.
$$
On this event $2W\bmod2$ is nonzero and has weight at least $\delta n$.

Independently let $T$ be the sum of $m$ independent random steps, each zero with probability $1/2$ and otherwise a uniformly chosen standard basis vector. Then $\|T\|_p\le m$. For fixed $W$ whose binary word has weight $j$, a single step has mean character $\tfrac12+\tfrac12(1-2j/n)=1-j/n$, so the mean at $T$ is $(1-j/n)^m$. Choose a fixed $m$ with $(1-\delta)^m\le1/2$. It follows that
$$
\mathbb E_T\operatorname{Re}\varphi(T)
\le 1-\frac5{12}(1-(1-\delta)^m)
\le\frac{19}{24}<\frac56.
$$
Thus $r_X(\varphi)\le m$ and $\operatorname{pd}_p(a,H)\le3m$. The ratio is at least $\delta n^{1/p}/(3m)$ uniformly. Finitely many smaller dimensions are absorbed using the universal lower bound in Banaszczyk–Stegliński, Theorem 3.1.

## 4. Companion: the uniform upper bound for $\operatorname{ps}$ when $p\ge2$

Assume $d_p(a,H)>2 n^{1/p}$, so $d_\infty(a,H)>2$. Let $g$ be a real even smooth function supported on $[-1,1]$, normalized in $L^2$. With the $e(-\langle x,\xi\rangle)$ Fourier convention, take $\xi$ of density $|\widehat{g^{\otimes n}}|^2$. It has mean zero and covariance $cI$, $c=\|g'\|_2^2/(4\pi^2)$. For each $h\in H$, disjointness of the support cube and its translate by $a+h$ gives
$$
\mathbb E\, e(\langle \xi,a+h\rangle)=0
$$
by Plancherel. Condition on all phases $e(\langle \xi,h_j\rangle)$ for a countable dense family $(h_j)$ in $H$. The conditional mean of $e(\langle \xi,a\rangle)$ vanishes, since multiplication by any finite product of the phases and their conjugates has expectation zero. Such trigonometric polynomials are dense in the continuous functions on the countable product torus by Stone–Weierstrass. They therefore determine the finite complex measure obtained by weighting the phase law by this conditional mean, and that measure is zero.

Take a conditionally independent copy $\xi'$ given these phases, using regular conditional probabilities on standard Borel spaces. Then $W=\xi-\xi'\in H^*$ almost surely by equality of the phases and continuity. The conditional expectation of $e(\langle W,a\rangle)$ is the squared modulus of that vanishing mean. Thus $\varphi(a)=0$ for $\varphi(x)=\mathbb E e(\langle W,x\rangle)$. Further, the second moment of $\langle W,x\rangle$ is twice the expected conditional variance of $\langle\xi,x\rangle$. By the cosine bound and $|x|\le n^{1/2-1/p}\|x\|_p$,
$$
\mathbb E\langle W,x\rangle^2\le 2c |x|^2,\qquad
\operatorname{Re}\varphi(x)\ge 1-4\pi^2c n^{1-2/p}\|x\|_p^2.
$$
Thus $\operatorname{pd}_p(a,H)\ge c' n^{1/p-1/2}$. Applying this estimate to $(ta,tH)$ and letting $t$ decrease to $2n^{1/p}/d_p(a,H)$ gives $d_p(a,H)/\operatorname{pd}_p(a,H)\le C\sqrt n$. Together with Sections 1–3 and the cited bounds this proves (2). $\square$
