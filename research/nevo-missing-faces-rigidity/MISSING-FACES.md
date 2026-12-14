# Lower bounds with a fixed vertex count and a bound on missing faces

Research draft. Proposed proof, pending external review. This extends the algebraic argument of [the rigidity note](PROOF.md).

Let $\Delta$ be a simplicial $(d-1)$-dimensional $\mathbb F_2$-homology sphere (including the link conditions), with $n$ vertices. Suppose all missing faces, i.e. inclusion-minimal nonfaces, have dimension at most $i$. Use the ordinary $g$-vector, $g_0=1$, $g_j=h_j-h_{j-1}$ for $1\le j\le\lfloor d/2\rfloor$; in particular $g_1=n-d-1$ when $d\ge2$. Use $1\le i\le d$.

**Theorem.**

1. One has
   $$
   g_j(\Delta)\ \ge\ g_1(\Delta)\qquad
   \left(2\le j\le\min\left\{d-i-1,\left\lfloor (d-1)/2\right\rfloor\right\}\right).
   \tag{1}
   $$
   If $d\ge5$ and $i\le d-3$, the graph is generically infinitesimally rigid in dimension $d+1$.
2. For every $i\ge(d-1)/2$, the ordinary $g$-vector of $\Delta$ dominates that of Nevo's model $S(i,d-1,n)$ componentwise. Thus so do its $h$- and $f$-vectors. This proves [Nevo's Conjecture 1.4](https://arxiv.org/pdf/0810.5487#page=3) and [Problem 3.1](https://arxiv.org/pdf/0810.5487#page=7) in that parameter range, with the **same $n$** in the comparison. The original uses integral homology spheres, which are included.

The unrestricted-vertex lower bounds comparing with $S(i,d-1)$ are due to [Goff–Klee–Novik, Theorem 3.1](https://sites.math.washington.edu/~novik/publications/missing-faces.pdf#page=5). [Novik–Zheng, Corollaries 2.4, 6.2 and 6.5](https://arxiv.org/pdf/2604.16905#page=17) give positivity $g_j\ge1$ in the range $j\le\min\{d-i,\lfloor d/2\rfloor\}$, levelness for an initial segment and inequalities including $g_a\le g_b g_{a+b}$ in their range. We use their Corollary 2.4 at an endpoint. The new input to (1) is injectivity from degree one by multiplication by a **single generic form of degree $j-1$** in a further linear quotient. This does not assert the general nonnegativity of Nevo's modified $g$-vectors (Conjecture 1.5).

## 1. Graded-algebra lemma

Let $A$ be a standard graded commutative Artinian Gorenstein algebra of socle degree $d$ over a characteristic-zero field $F$, with socle identification $\deg:A_d\to F$. Put $T=A_1$. Choose $k\ge2$ with $2k+1\le d$. Assume:

* the defining ideal in $\operatorname{Sym}(T)$ is generated in degrees at most $d-k$;
* for a generic $\ell\in T$, the form $\deg(\ell^{d-2k} a^2)$ on $R=A_k$ is anisotropic over $F(\ell)$.

Generic coordinates in fixed bases are independent indeterminates. For any $2\le j\le k$, adjoin a further generic $Z\in A_{j-1}$. Over $K=F(\ell,Z)$ we claim
$$
 \{y\in T: Zy\in\ell A_{j-1}\}=K\ell.                       \tag{2}
$$

We use perfect pairings of complementary graded pieces and the fact that products $A_a A_b$ span $A_{a+b}$. In particular an element of $A_s$ annihilating $A_t$ must vanish if $s+t\le d$. Here and below all spaces are extended to the current field.

Fix $y,w$ over $K$ with
$$
 Zy=\ell w,\qquad w\in A_{j-1}.
$$
Set $m=d-2k-1$, and introduce a further generic $p\in A_m$ if $m>0$, otherwise set $p=1$. The pairing on $R$
$$
 H(a,b)=\deg(p\ell a b)
$$
is anisotropic over $K(p)$. Indeed, anisotropy persists under purely transcendental extension by specialization of polynomial vectors over an infinite field. If $m>0$, substitute $p=\ell^m+\tau p'$ with $p',\tau$ indeterminate in any putative nonzero polynomial isotropic vector. The substitution is injective, and the lowest nonzero vector coefficient in $\tau$ would be isotropic for the original form. In particular $p\ell:R\to A_{d-k}$ is an isomorphism. Multiplication by $\ell$ is injective on every $A_s$ for $s\le k$, as seen by multiplying a putative kernel by $A_{k-s}$.

For $x\in T$, let $M_x$ be the self-adjoint operator on $R$ given by
$$
 p\ell M_x a=pxa,\qquad H(M_x a,b)=\deg(pxab).
$$
Then $M_x(\ell a)=xa$ and $M_x(ta)=M_t(xa)$ for $a\in A_{k-1}$ and $t\in T$.

## 2. The subspace independent of the auxiliary form

Put $q=k-j+1\ge1$ and $J=\ell A_{k-1}+Z A_q\subset R$. Differentiating $Z y=\ell w$ in arbitrary constant directions in $Z$ and in $\ell$ respectively gives
$$
 y A_{j-1},\ wT\ \subseteq \ell A_{j-1}+Z T .
$$
Multiplying by $A_{k-j}$ gives $y A_{k-1},w A_q\subseteq J$. Hence
$$
 M_y(\ell a)=ya,\qquad M_y(Z b)=wb
 \quad(a\in A_{k-1},\ b\in A_q).
$$
In particular $M_y$ preserves $J$, and **its restriction to $J$ is defined over $K$, independently of $p$**, even if its full operator is not. Anisotropy implies $J$ is nondegenerate, and $M_y$ preserves $J^\perp$ as well.

Write $C(x,t)=[M_x,M_t]$. This is skew-adjoint and kills $\ell A_{k-1}$. Apply the Jacobi identity to $\ell Z B$ for $B\in A_{q-1}$. All the terms acting first by commutators vanish, and $C(t,x)(yZB)=0$ since $yZ=\ell w$. What remains is
$$
 C(x,y)(ZtB)=C(t,y)(ZxB).
$$
Thus the multilinear expression
$$
 H\big(C(x,y)(Z a_1\cdots a_q),Z b_1\cdots b_q\big)
$$
is symmetric in $x$ and each $a_s$ and skew under interchanging the two lists of $q$ factors. Conjugating the first symmetry by the list interchange shows symmetry in $x$ and each $b_s$. This gives full symmetry, contradicting skewness unless the expression is zero. Together with the vanishing on $\ell A_{k-1}$ we have
$$
 H(C(x,y)J,J)=0\qquad(x\in T).                                \tag{3}
$$

The self-adjoint restriction $M_y|_J$ is semisimple. Otherwise the product of the distinct monic irreducible factors of its minimal polynomial over $K$, evaluated on the restriction, would be nonzero and nilpotent. A suitable power is nonzero self-adjoint with square zero, impossible by anisotropy of $H$ over $K(p)$. In characteristic zero the irreducible factors are separable. Pass to $K'(p)$ where $K'/K$ is a finite splitting field. The $p$ coordinates, if present, remain independent over $K'$. We use no anisotropy over this extension. Nondegeneracy persists, and the distinct eigenspaces $J_\alpha$ of the restriction are mutually orthogonal and nondegenerate.

By (3), $H(M_x J_\alpha,J_\beta)=0$ for $\alpha\ne\beta$, since the commutator pairing is this pairing times a nonzero eigenvalue difference. Let $P$ be projection onto one such eigenspace along all the others and $J^\perp$. It is self-adjoint, commutes with $M_y$, and satisfies
$$
 H\big((P M_x-M_x P)J,J\big)=0 .                             \tag{4}
$$
Its restriction to $J$ is the spectral projector of $M_y|_J$, given by polynomial interpolation at the distinct eigenvalues. Thus $P|_J$ is defined over $K'$, independently of $p$.

## 3. Derivatives and full products

Use coordinate derivatives $D$ in $\ell,Z$, at fixed $p$, in fixed bases. These extend uniquely to $K'$ by separability and still commute, since their commutators are derivations vanishing on $K$. We claim
$$
 H\big((DP)J,J\big)=0 .                                      \tag{5}
$$
Indeed, differentiating $p\ell M_y a=p y a$ for constant $a$ gives $DM_y=M_{Dy}-M_{D\ell}M_y$. Thus $DM_y$ has zero pairings between distinct $J_\alpha,J_\beta$. Differentiating $M_yP=PM_y$ as an operator identity before pairing, and taking such a block, gives the same vanishing for $DP$ because its coefficient is a nonzero eigenvalue difference. The diagonal blocks vanish by $P(DP)P=(1-P)(DP)(1-P)=0$, from $P^2=P$. This argument allows the eigenspaces and $J$ to vary.

For constant $a,b\in A_{k-1}$ put $f(a)=P(\ell a)$ and $Q(a,b)=H(f(a),\ell b)$. Every $Z$-derivative of $Q$ is zero by (5). For a constant $\ell$-direction $u\in T$,
$$
 \partial_{\ell,u}Q(a,b)
 =\deg(pu f(a)\ell b)+H(P(ua),\ell b)+H(f(a),ub)
 =3H(f(a),ub).
$$
Here (5) removes the derivative of $P$ and (4) moves $P$ past $M_u$ in the middle term, using $ua=M_u(\ell a)$. Taking any $Z$-derivative, the left side vanishes by commutation. The products $ub$ span $R$ and $H$ is independent of $Z$, so all $Z$-derivatives kill $f(a)$.

We will use twice that a vector $c\in J^\perp$ killed by all $Z$-derivatives must be zero. Differentiate $H(c,Zb)=0$ for constant $b\in A_q$ in every constant $Z$-direction; products $A_{j-1}A_q$ span $R$. Now for constants $x,t\in T$, $B\in A_{k-2}$, the vector
$$
 M_x f(tB)-M_t f(xB)
$$
is in $J^\perp$ by (4) and $M_x(\ell tB)=M_t(\ell xB)$. It is killed by all $Z$-derivatives, hence is zero. Multiplying by $p\ell$ gives
$$
 p\big(x f(tB)-t f(xB)\big)=0.
$$
Crucially $f$ is defined over $K'$, independently of $p$. Thus this identity holds for **every** $p\in A_m$. Pairing with $A_k$ and using $A_m A_k=A_{d-k-1}$ gives
$$
 x f(tB)=t f(xB)\quad\text{in } A_{k+1}.                     \tag{6}
$$

The $(d-1)$-linear function $\deg(f(a)b)$ on the linear factors of $a\in A_{k-1}, b\in A_{d-k}$ is symmetric by (6), which swaps any factor of $a$ with any factor of $b$. It factors through $A_{d-1}$ since each generating relation can be placed in the $d-k$ slots outside $f$. By perfect pairing this functional is $v\mapsto\deg(u_0 v)$ for a fixed $u_0\in T$ over $K'$. Pairing $A_k$ with $A_{d-k}$ gives $f(a)=a u_0$. All $Z$-derivatives kill $u_0$ since they kill $f$ and annihilation of $A_{k-1}$ forces a linear form to vanish.

For constant $x\in T$, differentiating in $\ell$ gives
$$
 a\,\partial_{\ell,x}u_0
    =(\partial_{\ell,x}P)(\ell a)+P(xa)
    \ \equiv\ M_x(a u_0)\pmod {J^\perp}
$$
by (4)–(5). Both extremes are killed by every $Z$-derivative, so again equality holds. Multiplying by $p\ell$ gives
$$
 pa(\ell\,\partial_{\ell,x}u_0-xu_0)=0.
$$
Vary $p$ as before, and use $A_m A_{k-1} A_k=A_{d-2}$ to conclude $\ell\,\partial_{\ell,x}u_0=xu_0$.

Extend $x\mapsto\partial_{\ell,x}u_0$ from a constant basis to a linear map $b:T\to T$ over $K'$. Then $\ell(t b(x)-x b(t))=0$, hence $t b(x)=x b(t)$ by injectivity on $A_2$. The $d$-linear function $\deg(b(x)c)$ on the factors of $x c$, $c\in A_{d-1}$, is symmetric. As above, it factors through $A_d$ and must be a scalar multiple of the degree functional. Consequently $b$ is scalar, say $\lambda I$, and $x(u_0-\lambda\ell)=0$ for every $x$, so $u_0=\lambda\ell$.

Thus $P$ is scalar on $\ell A_{k-1}$, necessarily zero or one. If zero, (4) implies that $P$ kills every $ZxB=M_x(\ell ZB)$ for $B\in A_{q-1}$, since $P(ZxB)\in J$ is orthogonal to $J$. This would kill all of $J$, impossible. Hence every eigenspace projector acts as identity on $\ell A_{k-1}$, so there is only one eigenspace. The restriction $M_y|_J$ is scalar. Evaluating it on $\ell A_{k-1}$ gives $y\in K\ell$ by generation and perfect pairing. This proves (2).

## 4. Application to spheres and to the fixed-vertex model

Take the Artinian reduction $A$ of the Stanley–Reisner ring by $d$ generic parameters over the rational function field in their coefficients over $\mathbb Q$. As in [the rigidity note, §4](PROOF.md), this is Gorenstein of socle degree $d$ and its defining ideal after eliminating the parameters is generated in degrees at most $i+1$. The generic anisotropy assumption in all needed degrees is [Karu–Xiao, Theorems 1.2–1.3](https://arxiv.org/pdf/2204.07758#page=3): the sum-of-variables form can be replaced by a generic linear form by diagonal rescaling of the variables and the corresponding invertible rational change of parameter coordinates. The Hilbert function of $A$ is $h(\Delta)$. Multiplication by $\ell$ is injective below degree $d/2$ by anisotropy, so $\dim(A/\ell)_j=g_j$ for $j\le\lfloor d/2\rfloor$.

Take $k=\min\{d-i-1,\lfloor(d-1)/2\rfloor\}$ when this is at least two. Then $i+1\le d-k$, and (2) gives injectivity of multiplication by $Z$ from $(A/\ell)_1$ to $(A/\ell)_j$, proving (1). For $j=2$, (2) says the two extra generic linear forms have only Koszul linear syzygies modulo the parameters. The degree-two matrix argument of [the rigidity note, §4](PROOF.md), with $d$ in place of five, now gives generic $(d+1)$-rigidity.

For the comparison with Nevo's model write $[s]=1+t+\cdots+t^s$ and $a=n-d-1$. The $h$-polynomial of a join is the product. The boundary of an $s$-simplex has polynomial $[s]$, and a stacked $(r-1)$-sphere on $N$ vertices, $r\ge2$, has polynomial $1+(N-r)(t+\cdots+t^{r-1})+t^r$, since stacking adds $t+\cdots+t^{r-1}$.

* If $d=2i+1$, the model is the join of the boundary of an $i$-simplex and a stacked $i$-sphere on $n-i-1$ vertices, or has the same $h$-polynomial: at $n=2(i+1)+2$, the exceptional presentation uses $[i]^2[1]$, giving the same formula. Hence
  $$
   h(S(i,d-1,n),t)=[i]\big(1+a(t+\cdots+t^i)+t^{i+1}\big).
  $$
  Multiplying by $1-t$ gives ordinary $g_j=a$ for $1\le j\le i$. This is covered by (1) and the common value of $g_1$.
* For $d/2\le i\le d-2$, put $r=d-i\ge2$. The model has
  $$
    h(S(i,d-1,n),t)=[i]\big(1+a(t+\cdots+t^{r-1})+t^r\big).
  $$
  Its ordinary $g_j$ are $a$ for $1\le j<r$, then $g_r=1$, then zero through $\lfloor d/2\rfloor$. Apply (1), [Novik–Zheng, Corollary 2.4](https://arxiv.org/pdf/2604.16905#page=5) for $g_r\ge1$, and ordinary $g$-nonnegativity.
* For $i=d-1,d$ the model has the stacked $h$-vector (including the simplex boundary at $n=d+1$), so ordinary $g$-nonnegativity suffices. In dimension zero the comparison is immediate.

These are all the stated model cases by [Nevo's definition, p. 3](https://arxiv.org/pdf/0810.5487#page=3). The model vertex-count minimum used in that definition also holds for $\mathbb F_2$-homology spheres, for example by Goff–Klee–Novik. Summing initial segments and using Dehn–Sommerville gives componentwise $h$-dominance, and $f_{s-1}=\sum_{j=0}^s\binom{d-j}{d-s}h_j$ gives componentwise $f$-dominance.