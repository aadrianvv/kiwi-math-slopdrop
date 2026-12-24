# Analytic invariant curves with an outgoing periodic side

Research draft. This strengthens the mechanism in [the non-injective case](PROOF.md), and also works for a homeomorphism with periodic points.

**Theorem.** Let $f$ be rational of degree at least two, let $C$ be a nonsingular real-analytic Jordan curve and suppose only $f(C)\subseteq C$. Assume some iterate $R=f^n$, $n\ge1$, fixes a point $p\in C$ and on one side near $p$ moves points along $C$ away from $p$ into that same side. Then $C$ is algebraic or $f$ is Lattès.

This includes any repelling periodic point on $C$, after squaring a return if necessary. It applies also when $f|_C$ is a homeomorphism with a periodic point: take an orientation-preserving return with fixed points. Its fixed set is finite, and it preserves every consecutive gap with a strict direction of motion on the gap. In this case the Lattès alternative is impossible. In particular, the theorem does not by itself classify the algebraic homeomorphism case or address homeomorphisms of irrational rotation number.

We use §§1, 3 and 4 of the linked note, following the general approach of [Eremenko (2012)](https://www.impan.pl/shop/en/publication/transaction/download/product/88356). The change is that we obtain a repetition of a **complex** joint image germ even if the entire real arm is injective. We give the inverse-continuation details because the attracting endpoint may be parabolic and no postcritical separation on its full neighborhood is assumed.

## 1. The arm and its endpoint

Use the parametrization $F$ of §1 of the linked note:
$$
 F\circ T=R\circ F,\qquad F(\mathbb R)\subset C,\qquad
 T(t)=\lambda t\ (\lambda>1)\quad\text{or}\quad T(t)=t+1 .
$$
It is transcendental meromorphic by taking degrees if rational. The real arm is the positive half-line for a dilation, or the full line for a translation; in both cases its initial end parametrizes the given outgoing side, and its final end corresponds to $t\to+\infty$.

If the arm is not injective, the conclusion follows already by §§3–4 of the linked note. Otherwise it traces an open arc of $C$ ending at a fixed point $a$ of $R$. On this arc $R$ acts increasingly and bijectively toward $a$. Thus, in a real straightening coordinate $x$ at $a$ chosen positive on this terminal subarc, $0<R(x)<x$ for small $x>0$. Either $a$ is attracting (including superattracting) or $R'(a)=1$ and
$$
 R(x)=x-cx^{m+1}+\cdots,\quad c>0,\quad m\ge1.
$$
The endpoint may coincide with $p$.

Take a small straightening disk $D$ around $a$, where a holomorphic Schwarz function $S$ agrees with complex conjugation on $C$. We work in sphere charts throughout. In $D$ choose a connected open set $U$ containing the terminal subarc except possibly $a$:
* For an attracting endpoint, take a small invariant disk about $a$.
* For a parabolic endpoint, take an attracting petal on which a univalent Fatou coordinate $W$ conjugates $R$ to translation by one, with image a truncated cone
$$
 \mathcal K=\{w:\Re w>M,\ |\Im w|<\Re w\}.
$$
Such a petal is obtained by applying the explicit construction in §1 of the linked note to the local inverse of $R$ and taking the preimage of this cone. In particular $W^{-1}(w)\to a$ as $\Re w\to\infty$ in the cone, and the chosen side near $a$ lies in $U$.

Write $P$ for the closure of the forward orbits of critical values of $R$ (including those values). In the first case $P\cap U$ is discrete away from $a$ and in the second case it is discrete in $U$. Indeed each of the finitely many critical orbits which ever enters $U$ tends thereafter to $a$, and orbits not entering have no limit in $U$.

Let $V$ be the component of $F^{-1}(U)$ containing the real tail. If $F$ is not injective on $V$, we have the required joint germ repetition: $F^*(t)=\overline{F(\bar t)}$ agrees with $S(F(t))$ throughout $V$ by the identity theorem on the real tail. The pair $(F,F^*)$ thus traces the same graph germ at distinct parameters with a common $F$-value there. The argument of §§3–4 of the linked note now applies verbatim: the normalized germ projection is not injective, which is the only repetition hypothesis used there.

## 2. Continuing the inverse

Suppose then that $F$ is injective on $V$. We show that its inverse on $F(V)$ extends univalently over $U$.

Pick a real tail point $t_0$ with $w_0=F(t_0)\notin P\cup\{a\}$. For any path from $w_0$ in $U\setminus(P\cup\{a\})$, the local inverse $b_N$ of $R^N$ with
$$
 b_N(w_0)=F(T^{-N}t_0)
$$
continues along that path for each positive integer $N$, because critical values of $R^N$ are avoided. On a fixed finite chain of simply connected coordinate disks around the path, avoiding $P$, the continued branches are univalent. They omit a common point different from $p$: use a critical value of $R$ different from $p$, which exists by Riemann–Hurwitz, and use forward invariance of $P$.

In a fixed target chart making this omitted point infinity, Koebe distortion gives on the entire path
$$
 |b_N(w)-b_N(w_0)|\le C_{\rm path}\,|b_N'(w_0)|,                    \tag{1}
$$
where the derivative uses a fixed source coordinate at $w_0$. Indeed subdivide the path into pieces in the inner halves of the disks. The distortion bounds control derivative ratios at successive points and image diameters there, with fixed factors for the changes of chart. This estimate applies also to a continued branch returning to a previously visited disk. At the initial point the chain rule gives
$$
 |b_N'(w_0)|=
 \frac{|F'(T^{-N}t_0)|\,|(T^{-N})'|}{|F'(t_0)|},
$$
with the corresponding charts. The numerator is nonzero, since $R^N F(T^{-N}t)=F(t)$ and $F$ is regular at $t_0$.

For the dilation, the path of these inverse branches lies for all large $N$ in the image under $F$ of a fixed small disk of univalence about zero, by (1) and $(T^{-N})'=\lambda^{-N}$. For the translation, $F$ is univalent on $|t-(t_0-N)|<N/4$ for large $N$, by its left cone of univalence. Its image there lies in the target chart as it approaches $p$, and contains the disk centered at $b_N(w_0)$ of radius
$$
 N |F'(t_0-N)|/16
$$
by Koebe's quarter theorem. Again this contains the whole lifted path by (1). In either case the local inverse of $F$ at $w_0$ continues along the path as $T^N\circ F^{-1}_{\rm local}\circ b_N$, using that disk of univalence. It stays in $V$ by connectedness.

As the punctured open set $U\setminus(P\cup\{a\})$ is path connected, we get a single holomorphic inverse $L$ there, by the assumed injectivity on $V$. It is univalent since $F\circ L$ is the identity. At each isolated deleted point this inverse extends meromorphically by injectivity and Picard. A pole is impossible: the image of a punctured neighborhood would contain a neighborhood of infinity, on which $F$ then tends to the deleted point, contrary to transcendence. The extension still has $F\circ L=\mathrm{id}$ and is therefore injective. This first fills in all the isolated punctures, and then also $a$ in the attracting-disk case by the same argument.

## 3. Contradiction

For an attracting endpoint this is already impossible: $L$ would have a finite value at $a$ whereas $L(F(t))=t$ on the real tail tending there. Here equality on the tail follows on the unpunctured points by construction and elsewhere by continuity.

For a parabolic endpoint the holomorphic injection
$$
 u=L\circ W^{-1}:\mathcal K\to\mathbb C
$$
satisfies $u(w+1)=T(u(w))$, first along the real tail in these coordinates and then by analytic continuation. It extends to a univalent entire function: at any $w$ use $T^{-k}(u(w+k))$ for sufficiently large integers $k$, independently of the choice, and test any two points with a common $k$. It is thus affine. This rules out the dilation, and in the translation case $u(w)=w+b$ for a constant $b$. Hence
$$
 F(w+b)=W^{-1}(w)\quad(w\in\mathcal K).
$$
For **each** $t\in\mathbb C$ we have $t+k-b\in\mathcal K$ for all sufficiently large integers $k$, so
$$
 R^k(F(t))=F(t+k)\longrightarrow a.
$$
But $F$ omits at most two values by Picard, and $R$ has infinitely many periodic points. For the latter elementary fact, the fixed-point count of $R^k$ with multiplicity is $(\deg R)^k+1$, while the multiplicities from any fixed finite collection of cycles stay bounded: for a root-of-unity multiplier pass to the first tangent-to-identity return, whose first nonlinear coefficient is multiplied by the iterate number without changing its order. Choosing a periodic value of $F$ other than $a$ gives the contradiction.

Finally if $f|_C$ is a homeomorphism, a Lattès map is excluded by the length metric descending from the Euclidean metric on its covering torus. Its length on the analytic curve is finite and positive, since at a cone point of order $s$ the density has an integrable singularity of order $1-1/s$. The map expands length by the factor $\sqrt{\deg f}>1$ off finitely many points, which is incompatible with mapping the curve once onto itself.
