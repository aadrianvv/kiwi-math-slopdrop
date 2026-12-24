# A two-form injection and Nevo's modified $g$-numbers

Research draft. Proposed proof, pending external review. This is a characteristic-two proof, independent of the spectral argument in the rigidity note. It gives a stronger numerical result than the fixed-vertex comparison alone.

Let $\Delta$ be a simplicial $(d-1)$-dimensional $\mathbb F_2$-homology sphere, with the homology-sphere condition imposed on all links. Write $n=f_0(\Delta)$, and assume that every missing face (inclusion-minimal nonface) has dimension at most $i$, where $1\le i\le d$. Let $g_0=1$ and $g_j=h_j-h_{j-1}$ for $1\le j\le\lfloor d/2\rfloor$ be the ordinary $g$-numbers.

**Theorem.**

1. Whenever $0\le a<b\le\lfloor d/2\rfloor$ and
   $$
    a+b\le \min\{d-i,\lceil d/2\rceil\},
   $$
   one has $g_b\ge g_a$. In fact, in the quotient of the face ring by $d+1$ generic linear forms in characteristic two, multiplication by a further generic form of degree $b-a$ injects degree $a$ into degree $b$.
2. For $i\ge(d-1)/2$, **all** of Nevo's modified $g^{(i)}$-numbers are nonnegative. In particular this proves [Nevo, Conjecture 1.5](https://arxiv.org/pdf/0810.5487#page=4) for this range, hence also his Conjecture 1.4 and Problem 3.1 comparing the $f$- and $h$-vectors with the model on the **same number of vertices**. His integral homology spheres are included.

For odd $d$ the restriction $b\le\lfloor d/2\rfloor$ matters: it excludes $(a,b)=(0,\lceil d/2\rceil)$, where the next ordinary difference is zero. The result is not the full conjecture for smaller $i$.

The inputs and close predecessors are as follows. For the known one-form Lefschetz and square anisotropy results for an Artinian parameter reduction, see [Karu–Xiao, Theorems 1.1–1.2](https://arxiv.org/pdf/2204.07758#page=2) and the work of Papadakis–Petrotou. [Novik–Zheng, Corollaries 2.4 and 6.2](https://arxiv.org/pdf/2604.16905#page=17) already give $g_b\ge1$ in the range of part 1 and an initial level sequence, respectively. We give the needed small-degree socle argument below. The unrestricted-vertex comparison with $S(i,d-1)$ is due to [Goff–Klee–Novik, Theorem 3.1](https://sites.math.washington.edu/~novik/publications/missing-faces.pdf#page=5). For the use of differentiation of membership equations and Frobenius splitting, compare [Hibi–Miyashita, Example 3.2 and Lemma 3.3](https://arxiv.org/pdf/2611.31151#page=6). There one multiplies by the product of all generic linear forms before differentiating. With their $q$ a scalar and the auxiliary ideal the whole ring, this gives membership of $uf$ if $f^2$ belongs and $2\deg u$ is at least the number of forms. For a quotient by $d+1$ linear forms, we need the conclusion for $f$ itself. We use a filtration by the number of distinct factors and low-degree socle vanishing. The other key step, in §3, is a twofold differentiation and symmetry argument that saves one degree at the endpoint.

## 1. Square detection up to the first socle degree

Let $S$ be any Stanley–Reisner ring over $\mathbb F_2$, with scalars extended to a rational function field $K$ containing the independent generic coefficients of linear forms $L_1,\ldots,L_N$. Extra independent parameters are harmless. Write $I=(L_1,\ldots,L_N)$, $C=S/I$. Suppose $C$ has no socle in degrees strictly below $u$: every member of $C_s$ killed by $C_1$ is zero for $s<u$. Thus if $s+r\le u$, an element in degree $s$ killed by $C_r$ is zero, by descending one factor at a time.

We claim that for homogeneous $f\in S_a$,
$$
 2a\le u,\quad f^2\in I\qquad\Longrightarrow\qquad f\in I.    \tag{1}
$$
Let $I^{[2]}=(L_1^2,\ldots,L_N^2)$. We induct on $r\ge1$ to put $f^2$ in $I^{[2]}+I^r$. Given membership at $r$, write
$$
 f^2 \equiv
 \sum_{\substack{E\subseteq[N]\\ |E|=r}}
 \left(\prod_{j\in E}L_j\right) C_E \pmod{I^{[2]}},
 \qquad \deg C_E=2a-r,
$$
since repeated factors already give squares. For a fixed $E$, differentiate once in the coefficients of each $L_j$ for $j\in E$, in arbitrary constant linear-form directions $x_j$. This takes place in $S$, **before** taking the quotient. Squares have zero derivative in characteristic two, even when $f$ has rational-function coefficients. The ideal $I^{[2]}$ is preserved by every derivative. Modulo $I$ the sole term left on the right is $(\prod_{j\in E}x_j)C_E$: all other terms retain a linear-form factor. Thus the class of $C_E$ is killed by $C_r$ and so is zero. This proves the induction step. At $r>2a$ we have $f^2\in I^{[2]}$.

For completeness, choose a $K^2$-linear projection $K\to K^2$ fixing $1$, followed by the square root, to obtain an additive map $\rho$ with $\rho(c^2 b)=c\rho(b)$ and $\rho(1)=1$. On monomials of $S$ put $\sigma(cX^\alpha)=\rho(c)X^{\alpha/2}$ if every exponent is even and zero otherwise. This is well defined because the nonface ideal is squarefree, and $\sigma(v^2 w)=v\sigma(w)$ termwise and by additivity. Applying it to $f^2=\sum L_j^2 w_j$ gives $f=\sum L_j\sigma(w_j)$, proving (1).

## 2. A second quotient

Return to the sphere and take $S=K[\Delta]$ with generic linear forms $\theta_1,\ldots,\theta_d,\ell$. Put
$$
 A=S/(\theta_1,\ldots,\theta_d),\qquad B=A/(\ell),\qquad T=A_1 .
$$
By the face-ring theorem for homology spheres, $A$ is standard graded Artinian Gorenstein of socle degree $d$, with Hilbert function $h$. Write $\deg:A_d\to K$ for a socle identification. The ideal of $A$ in $\operatorname{Sym} T$ is generated in degrees at most $i+1$, by eliminating the linear parameters from the monomial presentation. We use the perfect multiplication pairings in $A$ and the fact that $A_s A_t$ spans $A_{s+t}$.

Multiplication by $\ell$ is injective on $A_s$ for $2s<d$. This follows from the known Lefschetz theorem, or directly from (1): if $\ell v=0$, differentiate in the coefficients of $\ell$, which is allowed in $A$ since the parameters defining $A$ are independent of $\ell$. Then $xv+\ell D_x v=0$ for every constant linear form $x$. Multiplication by $v$ gives $xv^2=0$, hence $v^2=0$ since $2s<d$. Apply (1) to the first $d$ forms with $u=d$. Thus $\dim B_s=g_s$ up to $\lfloor d/2\rfloor$.

Fix
$$
 0\le k\le \min\{d-i-1,\lfloor(d-1)/2\rfloor\}.               \tag{2}
$$
There is no socle of $B$ in degrees $s<k$. Indeed, if $v\in A_s$ represents such an element, $xv=\ell F(x)$ for all $x\in T$, with $F:T\to A_s$ linear by the injectivity just proved. Then $\ell(xF(t)-tF(x))=0$, hence $xF(t)=tF(x)$ since $s+1\le k$. The multilinear function $\deg(F(x)c)$ in $x$ and the $d-s$ linear factors of $c$ is symmetric. It factors through $A_{d-s+1}$: by symmetry every generating relation can be placed among the $d-s\ge i+1$ factors of $c$. Perfect pairing gives $F(x)=xv'$ with $v'\in A_{s-1}$, where $A_{-1}=0$ (for $s=0$ the functional factors through zero). Then $T(v-\ell v')=0$ implies $v=\ell v'$. By (1) applied to the $d+1$ forms,
$$
 y\in B_a,\qquad 2a\le k,\qquad y^2=0
 \quad\Longrightarrow\quad y=0.                             \tag{3}
$$

## 3. Saving the last degree

Take the pair $a,b$ of part 1 and put $t=b-a\ge1$, $k=a+b-1=2a+t-1$, satisfying (2). Let $Z$ be a generic element of degree $t$, with independent coefficients on a fixed spanning set of degree-$t$ monomials. Enlarge $K$ accordingly from the outset.

Suppose $y\in A_a$ satisfies
$$
 Zy=\ell w,\qquad w\in A_{b-1}.
$$
Both $y,w$ may depend rationally on all the parameters. The two identities
$$
 Z y^2=\ell w y,\qquad Z w y=\ell w^2                        \tag{4}
$$
are in $A$. Denote a constant $Z$-direction by $X$ and the corresponding derivative by $D_X$. Differentiating the first identity yields
$$
 X y^2=\ell C(X),\qquad C(X)=D_X(wy)\in A_k .
$$
Since multiplication by $\ell$ is injective on $A_k$, the expression $C(X)$ depends only on the class of $X\in A_t$ and extends to a $K$-linear map $C:A_t\to A_k$. For constant $X,U$, the same injectivity gives $D_U C(X)=0$, by differentiating $X y^2=\ell C(X)$ in the $Z$-direction $U$. Now differentiate the second identity in (4), first in direction $X$ and then $U$. The first derivative gives $Xwy+Z C(X)=0$, and the second gives
$$
 X C(U)=U C(X).                                              \tag{5}
$$
This holds for all of $A_t$ by bilinearity.

Consider the multilinear function $\deg(C(X)c)$ on $t+d-k$ linear factors, grouped in $X\in A_t$ and $c\in A_{d-k}$. It is symmetric inside both groups. By (5) we may exchange the first group with any $t$ factors of the second. Since $d-k-t=d-2b+1\ge1$, this generates full symmetry: conjugate a transposition between an exchanged and an unexchanged factor of the second group by such an exchange. By the relation-degree bound $i+1\le d-k$, every generating relation can again be placed among the factors of $c$. Thus the function factors through $A_{t+d-k}$.

If $a=0$, then $k=t-1$, so $A_{t+d-k}=A_{d+1}=0$. Hence $C=0$ and $X y^2=0$ for every $X\in A_t$, forcing $y=0$. Otherwise, by perfect pairing the functional is multiplication by a fixed $v\in A_{k-t}=A_{2a-1}$ followed by degree. Thus $C(X)=Xv$. We get $X(y^2-\ell v)=0$ for every $X\in A_t$, hence $y^2=\ell v$ by perfect pairing and generation in degree one, since $2a+t=k+1\le d$. Now $2a\le k$ and (3) gives $y\in\ell A_{a-1}$. This proves the claimed injectivity.

## 4. Computing the modified coefficients

Write $[e]=1+t+\cdots+t^e$, and for $D\ge0$ put $P(D)=[i]^q[s]$ for $D=qi+s$, $0\le s<i$. This is the same polynomial as Nevo's $P_{D-1,i}$ (the convention at exact multiples is immaterial). By definition the modified numbers $c_j=g_j^{(i)}$ satisfy
$$
 h(\Delta,t)=\sum_{a=0}^{\lfloor d/2\rfloor} c_a t^a P(d-2a).
$$
Read ordinary $g_j$ by multiplying by $1-t$ and taking coefficient $j$ for $0\le j\le\lfloor d/2\rfloor$. Put $r=d-i$.

First let $i\ge d/2$. The term with $2a\le r$ has $P(d-2a)=[i][r-2a]$, contributing $c_a$ at each ordinary index in $[a,r-a]$ and zero elsewhere in the first half. If $2a>r$, then $P(d-2a)=[d-2a]$ and the only contribution in the first half is $c_a$ at index $a$. Thus $c_0=1$ and
$$
 \begin{array}{ll}
 c_j=g_j-g_{j-1}, &1\le j\le\lfloor r/2\rfloor,\\
 c_j=g_j-g_{r-j}, &r/2<j\le r,\\
 c_j=g_j, & r<j\le\lfloor d/2\rfloor .
 \end{array}                                                \tag{6}
$$
When $r$ is even its midpoint belongs **only** to the first range. In each difference the smaller index is strictly less than $j$, their sum is at most $r$, and $r\le\lfloor d/2\rfloor$. Hence part 1 and ordinary $g$-nonnegativity apply. This includes $r=0,1$ with empty ranges omitted.

At the remaining boundary $d=2i+1$, now $r=i+1$. For $a\ge1$ the same contributions apply, but $P(d)=[i]^2[1]$ contributes $1$ at index zero and $2$ throughout $1,\ldots,i$. Consequently $c_1=g_1-2\ge0$ by the known minimum vertex count $n\ge2(i+1)+2$ [Goff–Klee–Novik, Theorem 3.1](https://sites.math.washington.edu/~novik/publications/missing-faces.pdf#page=5). For $2\le j\le i$, (6) still holds: in the second range $r-j\ge1$, so the constant $2$ cancels. The compared indices again sum to at most $r=\lceil d/2\rceil$ and the larger is at most $i=\lfloor d/2\rfloor$. This proves nonnegativity in every claimed case.

Nevo's model $S(i,d-1,n)$ has the same $c_0,c_1$ (whenever defined) and $c_j=0$ for $j\ge2$, as noted immediately after [Conjecture 1.5](https://arxiv.org/pdf/0810.5487#page=4). Each basis polynomial has nonnegative coefficients. This gives the fixed-$n$ $h$-comparison and hence the $f$-comparison by the nonnegative change of coordinates.