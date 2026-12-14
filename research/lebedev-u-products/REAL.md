# Real factorization with prescribed common zero set

Companion to [the complex factorization](PROOF.md). Research draft, not externally reviewed. We use the notation $U,V,\mathcal W$ and the oscillation estimate (2) there. This addresses the real-valued analogue of [Lebedev (2018), Remark 1](https://arxiv.org/pdf/1807.03949#page=9); the relation with Olevskiĭ's three-function theorem is detailed in the main note.

**Theorem.** Every real continuous function $f$ on the circle is a product $ab$ of real-valued $a,b\in U$ with
$$
\|a\|_U+\|b\|_U\le C\sqrt{\|f\|_\infty},
\qquad Z(a)=Z(b)=Z(f).
$$
Here $Z$ denotes the zero set. Unlike for complex factors, pointwise comparability of the factors to $\sqrt{|f|}$ is in general impossible, even for a nonnegative function with a single zero.

The difficulty with zeros is that a continuous pair of real numbers having a fixed nonzero product cannot switch branches of its hyperbola. In particular, the zero-mean phase loop used for starting complex factors cannot be used here. We start instead with two signed majorants and decrease the product in absolute value by oscillating on one branch.

## 1. Signing component intervals

Let $I_i$ be pairwise disjoint open arcs, with prescribed marks $\sigma_i=\pm1$. Write $I_i[w]$ for $I_i$ shortened by $w\ge0$ at both ends, empty if its length is at most $2w$. We claim there are signs $\epsilon_i=\pm1$ such that
$$
\sup_{w\ge0,\ n\ge0}
\left\|S_n\!\left(\sum_i\epsilon_i \sigma_i^e1_{I_i[w]}\right)\right\|_\infty\le C
\qquad(e=0,1).
\tag{R1}
$$
The functions inside the projections are bounded measurable, not asserted continuous. The constants are absolute.

### A discrepancy estimate in scaled coordinates

Work separately with each dyadic length class $L\le |I_i|<2L$, lifting left endpoints into $[0,2\pi)$ and dividing coordinates by $L$. Write $x_i$ for scaled left endpoints and $l_i$ for lengths; the $x_i$ are separated by at least one and $1\le l_i<2$. In each such finite class signs can be chosen so that, for any interval $J$ of length $S\ge1$ and all $\xi\in\mathbb R,\ q\ge0,\ e=0,1$,
$$
\left|\sum_{x_i\in J}\epsilon_i\sigma_i^e
\int_{x_i+q}^{x_i+l_i-q}e^{i\xi u}\,du\right|
\le C S^{11/12}.
\tag{R2}
$$
Reversed intervals mean zero.

Use nested half-open grid blocks of lengths $T_j=2^{2^j}$, $j\ge0$, with endpoints in $T_j\mathbb Z$. We ensure the stronger estimate $C_1 T_j^{2/3}$ on whole blocks at every level. Each parent of length $T=T_j$, $j\ge1$, consists of $B=T_{j-1}=\sqrt T$ children. After signing the children, flip all signs in each child by one independent random sign. This preserves all finer estimates. Each child's contribution at a fixed choice of parameters has modulus $\le C_1 B^{2/3}$. The elementary random-sign tail bound applied to the real and imaginary parts yields a parent estimate
$$
 C_2 C_1 B^{2/3}\sqrt{B\log T}
$$
simultaneously for both $e$ and a mesh of spacing at most $T^{-3}$ in $|\xi|\le T$, $0\le q\le1$, with positive probability for a large enough absolute $C_2$. Indeed the mesh can be chosen to have $O(T^7)$ pairs, while each failure probability is at most $4\exp(-c C_2^2\log T)$. Translate the block to start at zero, removing a common unit factor. The sum is then Lipschitz with constants $O(T^2)$ in $\xi$ and $O(T)$ in $q$, independently of the signing, so interpolation costs $O(1)$. For $|\xi|>T$ the estimate is trivial from $2/|\xi|$ per term, and $q\ge1$ gives zero. Because $B^{2/3}\sqrt B=T^{7/12}$, the bound is $\le C_1 T^{2/3}$ at all sufficiently large levels. The finitely many smaller levels hold trivially by taking $C_1$ large. This inductive signing works simultaneously on the finitely many occupied blocks at each level; compactness gives signs valid at all levels (there are only finitely many signs in a class).

For a general interval take $T_j\le S<T_j^2$, $j\ge1$. Partition it into complete blocks of length $B=T_{j-1}$ and two end pieces, assigning at most two boundary points separately if needed. The bound is
$$
O(SB^{-1/3}+B)=O(S^{11/12}),
$$
since $S^{1/4}<B\le S^{1/2}$. Smaller $S\ge1$ cost a constant. This proves (R2).

### Summing for the symmetric kernel

Fix the evaluation point and use a lifted distance coordinate $t\in[-\pi,\pi]$ from it. Put $N=n+1/2$, so the kernel is $\sin(Nt)/\sin(t/2)$. The contribution of $|t|\le1/N$ is $O(1)$ by boundedness. On either side separately use shells $r\le |t|\le2r$ with $r$ dyadically increasing from $1/N$, clipping the last shell. Write $A=Nr\ge1$.

For a class with $L\le r$, put $z=r/L\ge1$. On every subinterval of the shell, the integral of the signed, trimmed indicators of this class against $e^{iNt}$ has magnitude
$$
\ll L z^{11/12}.
$$
Indeed (R2) applies with $\xi=NL$, $q=w/L$, up to a phase and a bounded number of cuts at the period seam. Taking original left endpoints within the integration interval entails at most two partially included or missed arcs at its ends by disjointness; their contribution is $O(L)$. We also have the elementary bound $O(z/N)$ since there are $O(z)$ arcs and the integral on each is $O(1/N)$. Both estimates hold with $-N$ as well. Partial summation against $1/\sin(t/2)$, of size plus variation $O(1/r)$, shows that this class contributes at most
$$
 C\min(z^{-1/12},z/A).
$$
Summing over the geometric values of $z\ge1$ costs $O(A^{-1/13})$, by splitting at $A^{12/13}$. All longer classes $L>r$ together contribute $O(1/A)$ since at most a bounded number of disjoint original arcs longer than $r$ can meet the shell. The bounds sum over shells, proving (R1). All integrals against a fixed kernel may also be taken first over finitely many classes and passed to the limit by bounded convergence.

## 2. Majorants with compatible signs

Normalize $\|f\|_\infty=1$ and set $\Omega=\mathbb T\setminus Z(f)$. On the component arcs of $\Omega$ prescribe $\sigma_i=\operatorname{sign}(f|_{I_i})$ and take the signing of (R1). We construct real $P,Q\in U$, smooth on $\Omega$ and vanishing off it, with
$$
\|P\|_U+\|Q\|_U\le C,\qquad
p:=|P|=|Q|\ge4\sqrt{|f|},\qquad P Q=p^2\operatorname{sign} f .
\tag{R3}
$$
If $\Omega=\mathbb T$ take $P=4$, $Q=4\operatorname{sign} f$. Otherwise take $w_j\downarrow0$ so small that
$$
\operatorname{dist}(t,Z(f))\le 2w_j\quad\Longrightarrow\quad |f(t)|\le4^{-j}.
$$
Convolve each signed sum from (R1) at $w=w_j$ with a nonnegative smooth bump of integral one supported on $[-w_j/2,w_j/2]$, giving $P_j$ for $e=0$ and $Q_j$ for $e=1$. These smooth functions have bounded $U$ norms by (R1). They are zero off $\Omega$, and within each component are its respective signs times the same nonnegative function, equal to one in magnitude where the distance to the zero set is at least $2w_j$.

Use $P=4\sum_{j\ge1}2^{-j}P_j$ and the corresponding $Q$. These converge in $U$; locally in $\Omega$ the tail is constant. At a point of $\Omega$ let $k$ be the first index with distance at least $2w_k$. The tail from $k$ onward gives $p\ge4\cdot2^{1-k}$, whereas $\sqrt{|f|}\le2^{1-k}$ by the choice at $k-1$ or normalization for $k=1$. This proves (R3).

## 3. Real mean-one loops

For $s\ge0$ let $\lambda=\lambda(s)\ge0$ be chosen so that
$$
H_s(u)=\sqrt{e^{-s}+\lambda^2\cos^2 u}\quad\text{has average one.}
$$
Existence and uniqueness follow by monotonicity; $\lambda\le\pi/2$ by comparison with $\lambda|\cos u|$. The parameter is smooth for $s>0$, and near zero it is a smooth function of $\sqrt{s}$ with $\lambda=O(\sqrt s)$. Indeed the implicit equation in $\lambda^2$ is smooth near $(s,\lambda^2)=(0,0)$, with derivative $1/4$ in $\lambda^2$ and $-1/2$ in $s$.

The two strictly positive functions
$$
L_\pm(s,u)=H_s(u)\pm\lambda\cos u
$$
have mean one and product $e^{-s}$. They are bounded absolutely, with $|L_\pm-1|\lesssim\min(1,\sqrt s)$. Uniformly for $j\ne0$ their Fourier coefficients in $u$ satisfy
$$
|\widehat L_\pm(s,j)|\le C\,\min(1,\sqrt s)/j^2 .
\tag{R4}
$$
To check this even as $e^{-s}$ becomes tiny, put $h=\lambda\cos u$. Then
$$
H_s''=e^{-s}(h')^2/H_s^3+hh''/H_s .
$$
The first term is nonnegative, the second has magnitude at most $|h''|$, and their sum integrates to zero over the period. Thus $\int |H_s''|\le2\int |h''|\lesssim\lambda$. Integrating by parts twice proves (R4).

## 4. Decrease the product

On $\Omega$ define $\tau=\log(p^2/|f|)\ge\log16$. Take smooth approximations $\tau_n$ on $\Omega$, $n\ge1$, with
$$
\tau-2\cdot4^{-n}\le\tau_n\le\tau-4^{-n}.
$$
These exist by a smooth locally finite partition of unity, approximating the midpoint within the half-width. In particular $\tau_n$ increase strictly. Choose smooth cutoffs $0\le\eta_n\le1$ compactly supported in $\Omega$, equal to one where $p\ge2^{-n}$ and zero where $p\le2^{-n-1}$, by smooth separation. Thus $\eta_n=1$ on the support of $\eta_{n-1}$ for $n\ge2$. Let
$$
d_0=0,\qquad d_n=\eta_n^2\tau_n,\qquad s_n=d_n-d_{n-1}.
$$
Extend by zero off $\Omega$. Then $s_n\ge0$ and $\sqrt{s_n}$ is smooth: where $\eta_n>0$ the difference is strictly positive, and near the zero set of $\eta_n$ in $\Omega$ its square root is $\eta_n\sqrt{\tau_n}$. All supports here are compact in $\Omega$.

Start at $a_0=P,\ b_0=Q$. With a large integer $N_n$ chosen below, set
$$
a_n=a_{n-1}\,L_+(s_n(t),N_n\sin t),\qquad
b_n=b_{n-1}\,L_-(s_n(t),N_n\sin t).
$$
Their product is $P Q e^{-d_n}$. At a fixed point of $\Omega$ there are at most two potentially large steps: at the first index with $\eta_n>0$ and at the next index. After that $s_n=\tau_n-\tau_{n-1}\le2\cdot4^{-(n-1)}$, so the subsequent factors are at most $1+C2^{-n}$. Hence for all $n$ and all frequency choices,
$$
|a_n|+|b_n|\le C p.
$$

Before substituting $u=N_n\sin t$, the differences from the preceding pair are $a_{n-1}(L_+(s_n,u)-1)$ and $b_{n-1}(L_-(s_n,u)-1)$. They are smooth on $\mathbb T^2$, since the preceding pair is smooth on $\Omega$ and the changes are supported compactly there, and their averages in $u$ vanish. Both differences have $\mathcal W$ norm $O(2^{-n})$. Indeed for $n\ge2$, where $p\ge2^{-(n-1)}$ we have $s_n=\tau_n-\tau_{n-1}\lesssim4^{-n}$, and elsewhere the preceding amplitudes are already $O(2^{-n})$. Apply (R4) coefficientwise on these two sets and sum over $j\ne0$. The first step is bounded absolutely. By (2) of the main note we can choose $N_n$ so that
$$
\|a_n-a_{n-1}\|_V+\|b_n-b_{n-1}\|_V\le C2^{-n}.
$$
Only the increments are required to be in $V$. Thus $a_n,b_n$ converge in $U$ to a real pair with absolutely bounded norms. Their product equals $f$ since $d_n\to\tau$ on $\Omega$ and both factors vanish on $Z(f)$. This proves the asserted equality of zero sets too. Rescale both by $\sqrt{\|f\|_\infty}$; for the zero function take both zero.

## 5. A limitation on balance

Here is a continuous $f\ge0$ with just one zero for which no real $a\in U$ satisfies $c\sqrt f\le |a|\le C\sqrt f$ with $0<c\le C<\infty$. Choose disjoint intervals $[l_j,r_j]\subset(0,1)$ tending to zero, and half-integers $N_j=n_j+1/2$, recursively as follows. Start with $r_1<1$. Given $r_j$, take $l_j$ so small that
$$
T_j=2^{-j}\log(r_j/l_j)>j^2\left(1+\sum_{i<j} T_i\right),
$$
then $N_j>10/l_j$, then $r_{j+1}<\min(l_j/2,1/N_j)$. Take continuous cutoffs $0\le\chi_j\le1$ supported on the indicated intervals and equal to one on $[2l_j,r_j/2]$ (make $r_j/l_j>8$ throughout). Set
$$
\sqrt f(t)=|\sin(t/2)|+\sum_{j\ge1}2^{-j}\chi_j(t)\max(0,\sin(N_jt))
$$
using $-\pi\le t\le\pi$. A real comparable $a$ would have constant sign on the punctured circle; take it positive. In $S_{n_j}a(0)$ the baseline can cost only $O(C)$ since it cancels the denominator in $D_{n_j}$. On the $j$th interval the spike occurs only where the kernel is positive and contributes at least $c' c\, T_j-O(c)$, by integrating the squared positive half-wave over $[2l_j,r_j/2]$ against $1/t$ and summing complete periods. Earlier spikes cost at most $O(C\sum_{i<j} T_i)$ in absolute value, and all later ones together cost $O(C N_j r_{j+1})=O(C)$. These comparisons follow directly by using the lower bound on $a$ on the positive part of the kernel and the upper bound on the negative part. The sums would therefore be unbounded. $\square$
