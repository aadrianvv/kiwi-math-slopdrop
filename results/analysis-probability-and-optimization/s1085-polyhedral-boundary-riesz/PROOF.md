# An exponential Riesz basis on the tetrahedron boundary, and on its products with boxes

**Theorem.** Let $r\ge0$. If $P$ is an invertible affine image of a tetrahedron times $[0,1]^r$, its boundary with $(r+2)$-dimensional Hausdorff measure admits a Riesz basis of exponentials. In particular this holds on every tetrahedron boundary. No conclusion on the corresponding volume-measure problem is used or needed.

Use coordinates
$$
      0\le x\le y\le z\le1,\qquad w\in[0,1]^r .
$$
An affine change only changes frequencies by a transpose and the measure on each face by a positive constant. Use ordinary parameter measures on the faces, ignoring their null intersections. Write $e(s)=\exp(2\pi\mathrm i s)$. The proof will expose just one actual slot per block on the faces to be targeted. The other columns of that block serve bona fide coordinates in a different part of the boundary.

## 1. One directly filled part and the remaining references

Let $H$ denote the two faces $y=z$ and $x=y$ together. They are parametrized by the lower and upper halves of a square via
$$
     S=x-y+z,\quad T=y.
$$
On $y=z$ we have $(x,y,z)=(S,T,T)$ with $S\le T$, and on $x=y$ we have $(x,y,z)=(T,T,S)$ with $T\le S$. In particular $x=\min(S,T)$ throughout. Denote the other faces by $B$ ($x=0$), $C$ ($z=1$) and $D_i$ (the pair $w_i=0,1$ together).

Take $\delta_1=0,\delta_2=1/3$, $\Lambda=(2\mathbb Z+\delta_1)\cup(2\mathbb Z+\delta_2)$. On $[0,1]$ these exponentials are a Riesz basis: write $w=(s+j)/2$, $j=0,1$, invert the constant matrix with columns $v(\delta_g)=(1,e(\delta_g/2))^t$, remove $e(\delta_g s/2)$ and take ordinary Fourier coefficients. Writing $v(\delta_g+1)=\sum_h\beta_{hg}v(\delta_h)$, both $\beta_{gg}$ are nonzero since the shifted residue is distinct from the other residue modulo 2. At the indices $2(K+n)+\delta_g$, the coefficients of $e((2K+\delta_g+1)w)$ are $\beta_{gg}J(1/2-n)$ with $J(t)=\int_0^1e(ts)\,ds$.

The reference basis on $H$ consists of actual ambient exponentials
$$
  e\big(mS+nT+\lambda\cdot w+ a(\lambda)x\big),\qquad
  m,n\in\mathbb Z,\quad\lambda\in\Lambda^r,\quad a(\lambda)=3\sum_i\lambda_i\in\mathbb Z .
  \tag{1}
$$
This is a Riesz basis: first take dual coefficients in $w$ in the product basis, then at each layer $\lambda$ multiply by $e(-a(\lambda)\min(S,T))$ and take ordinary square Fourier coefficients. In particular the shear is removed **at the coefficient layer**, not at the input frequency. The linear forms $S,T,w_i+3x$ restrict to independent forms on every one of $B,C,D_i$. Indeed their common kernel has direction $(1,0,-1,-3,\ldots,-3)$ transverse to all these hyperplanes. Thus the restrictions of (1) to each remaining face have separated frequencies and are Bessel with fixed bounds. Throughout, the separated-frequency upper estimate on a bounded patch follows from a smooth compactly supported majorant and the Schur test on its rapidly decreasing Fourier kernel.

On $B,C$ use respectively variables $(u,v)=(y,z),(x,y)$, with reference functions
$$
       (e(ju+kv)-e(ku+jv))e(\lambda\cdot w),\qquad j<k\text{ integers},\quad\lambda\in\Lambda^r.
       \tag{2}
$$
On $D_i$ take
$$
 e(\delta_g w_i+\lambda\cdot w_{\hat i})\sum_{\pi\in\mathfrak S_3}\operatorname{sgn}(\pi)
       e(j_{\pi(1)}x+j_{\pi(2)}y+j_{\pi(3)}z),
 \quad j_1<j_2<j_3\text{ integers},\quad\lambda\in\Lambda^{r-1},\quad g=1,2 .
 \tag{3}
$$
These are Riesz bases. On the ordered simplex the alternating sums are orthonormal and complete by antisymmetric extension to the cube and its ordinary Fourier basis. At the two faces in $D_i$ the two-channel phase matrix is invertible. Let $U$ be the direct sum of all the reference syntheses. Slots are its coefficient indices. A reading at a slot means the appropriate inverse synthesis coordinate.

Every slot of (2) or (3) will be a target. A finite set of slots of (1) will be reserved for each such target. The remaining slots of (1) are filled directly by those same single exponentials. For $r=0$ interpret all empty tensor factors as scalars and omit (3) and §4.

## 2. A half-square coefficient calculation

Take $f(t)=1-t$ or $t$, and $q=1/2$. Define, for $0\le s\le1$,
$$
 g(s)=\tfrac12\sum_{b=0}^1 f((s+b)/2),\qquad
 h(s)=\tfrac12\sum_{b=0}^1 f((s+b)/2)e(q(s+b)/2).
$$
Thus $1/4\le g\le3/4$. For $-N\le l,n\le N$ use
$$
 A_{ln}=\int_0^1 f(t)e(2(n-l)t)\,dt,\qquad
 b_l=\int_0^1 f(t)e((q-2l)t)\,dt.
$$
Then $A$ is the compression of multiplication by $g$ in Fourier coordinates and $b$ is the truncation of the Fourier coefficients of $h$, by splitting into halves. Set $c^{(N)}=A^{-1}b$. It has bounded $\ell^2$ norm. Moreover, for a nonzero constant $\kappa$ depending on $f$,
$$
    \sum_{n=1}^N c_n^{(N)}=\kappa\log N+O(1),\qquad
    \sum_{n=-N}^{-1} c_n^{(N)}=-\kappa\log N+O(1).
    \tag{4}
$$
Indeed $h/g$ is smooth on the closed interval, with different endpoint values: for $1-t$ the value at 1 is $e(q/2)$ and that at 0 a strict convex combination of $1,e(q/2)$; for $t$ the value at 0 is $e(q/2)$ and that at 1 a strict convex combination of $e(q/2),e(q)$. The Fourier coefficients $c_n$ of $h/g$ are $\kappa/n+O(n^{-2})$ for $n\ne0$, by parts twice using the same signed $n$, with $\kappa=((h/g)(0)-(h/g)(1))/(2\pi\mathrm i)$. Their omitted $\ell^2$ tail is $O(N^{-1/2})$. Multiplication by $g$ sends the full coefficients to those of $h$, so the truncated coefficients differ from $c^{(N)}$ in $\ell^2$ by $O(N^{-1/2})$ using $\|A^{-1}\|\le4$. Hence their finite $\ell^1$ difference is $O(1)$ as claimed.

## 3. Targeting $B$ and $C$

Fix a slot (2). Take ordinary columns indexed by $-N\le n\le N$ at $s=K+2n$, and one extra at $s=K+q$, for a large positive integer $K$. Write $a=a(\lambda)$. Use the following linear phases, always adding $\lambda\cdot w$:
$$
\begin{array}{c|c|c}
\text{target} & \text{phase before adding }\lambda\cdot w &\text{reserved }(m,n',\lambda)\text{ in (1)}\\\hline
 B & (s+a)x+j y+k z &(K+2l,j+k,\lambda)\\
 C & j x+k y+s z &(K+2l,j+k-a,\lambda)
\end{array}
$$
For ordinary columns with $n<0$ interchange $j,k$ in the phase only. Reserve the listed slot for every $-N\le l\le N$.

We describe the readings on $H$ up to an arbitrarily small error for fixed $N$ and sufficiently late $K$. For $B$ on $y=z$, after the reference demodulation, the phase is $s S+(j+k)T$. For $C$ on $x=y$ it is $s S+(j+k-a)T$. The integrations in $T$ at the desired slots therefore give exactly the matrix and extra vector of §2 with $f=1-S$ for $B$ and $f=S$ for $C$. On the opposite half the large frequency is instead in $T$: for $B$ the phase is $k S+(s+j)T$, and for $C$ it is $(j-a)S+(s+k)T$, interchanging $j,k$ as indicated. The finitely many readings from that half tend to zero by Riemann–Lebesgue. We shall account for this error in §5.

At the target the ordinary columns with $n\ge0$ give the first term of (2), those with $n<0$ its second term without the minus sign. The extra gives the first term times $\gamma$, where $\gamma=1$ for $B$ and $\gamma=e(q)$ for $C$. Write $u$ for the scalar target datum and $w'$ for the vector of reserved data (distinct from the ambient variable $w$). Use raw coefficients
$$
 z_*=\frac{u}{G},\quad G=\gamma-\sum_{n=0}^N c_n^{(N)},\qquad
 z=A^{-1}w'-c^{(N)}z_*.
 \tag{5}
$$
For sufficiently large $N$ this is a square isomorphism with norms and inverse norms bounded in terms of $N$, uniformly in slots and centres. It gives the reserved data exactly for the main half readings; on $w'=0$ it has raw norm $O(|u|/\log N)$. The two target coefficients for $w'=0$ are $u$ and $-u+O(|u|/\log N)$ by (4). Over all targets of a face the error therefore has synthesis norm $O(1/\log N)$: the individual planar terms are Bessel by restriction from the full square, also with the product factors. The $w'$ contribution there is bounded in terms of $N$ by the same reasoning.

## 4. Targeting the pair $D_i$

Fix one slot (3) and write $\phi_\pi=e(j_{\pi(1)}x+j_{\pi(2)}y+j_{\pi(3)}z)$, $J_0=j_1+j_2+j_3$, $\pi_0=\mathrm{id}$. For each $1\le|n|\le N$ write $\tau_n=2(K+n)+\delta_g$, and $\tau_*=2K+\delta_g+1$. Use columns
$$
      \phi_\pi\,e(\lambda\cdot w_{\hat i}+\tau_n w_i)
$$
for **five** permutations at that $n$. At positive $n$ omit one fixed permutation other than $\pi_0$; at negative $n$ omit $\pi_0$. Use one extra column at $\tau_*$ with $\pi=\pi_0$.

### Why there are exactly five useful readings per layer

On $H$, project at the $w$-layer $\ell_n$ consisting of $\lambda$ and $\tau_n$. Before removing the shear, the six planar traces have these descriptions:

* on $S\le T$, $\phi_\pi=e(j_{\pi(1)} S+(J_0-j_{\pi(1)})T)$;
* on $T\le S$, $\phi_\pi=e(j_{\pi(3)} S+(J_0-j_{\pi(3)})T)$.

These are incidences of the six permutations with three choices at each of two ends, joined when the choices differ. The resulting bipartite graph is a six-cycle. The map summing incident coefficients at each vertex therefore has rank five: its kernel consists of alternating values around the cycle, i.e. multiples of $(\operatorname{sgn}\pi)_\pi$. Any five columns are independent.

Each set of three vertex functions on its own half-square is uniformly linearly independent in $L^2$. For clarity, any bounded number of distinct integer frequency vectors has a uniform lower bound on a fixed patch with nonempty interior. Otherwise translate the frequencies and take a sequence of counterexamples, passing to subsequences so every pairwise difference is either fixed or goes to infinity in norm. The Gram matrices converge by Riemann–Lebesgue to a block diagonal matrix of positive definite Gram matrices of finitely many distinct exponentials on that patch, impossible. Independence in a finite block follows by restriction to a line segment in a generic direction, using continuity and a Vandermonde derivative test. The two half-squares have disjoint interiors. Thus the five-column map just considered is uniformly bounded below. This persists after multiplying both halves by $e(-a(\ell_n)\min(S,T))$.

We may reserve five **individual** Fourier coordinates $(m,n')$ on the square at layer $\ell_n$ such that the matrix $L_n$ of these five columns in those five coordinates has uniformly bounded inverse. Indeed each vertex function after demodulation is the indicator of one half-square times an integer modulation: on the first half subtract $a(\ell_n)$ from the first frequency, on the second from the second. Its Fourier tail outside a fixed-radius box about that modulation is uniformly small by Parseval. Take the union of six such boxes with radius large enough to retain half the uniform lower bound on the five-column map. The number of rows is now bounded by an absolute constant; Cauchy–Binet gives a five-row minor with determinant bounded below in modulus, and the entries are bounded. This proves the assertion. These are actual slots of (1). Different $n$ use different layers.

At these five readings all integer columns from other layers give zero. The extra column has vector of readings
$$
        R_n L_n d_n,\qquad
 R_n=\beta_{gg}J(1/2-n),\qquad
 d_n=\begin{cases}
      e_{\pi_0},& n>0,\\
      \big(-\operatorname{sgn}\pi\big)_{\pi\ne\pi_0},& n<0,
     \end{cases}
$$
where $e_{\pi_0}$ is the coordinate vector of the included identity column. Indeed extraction in $w$ gives the scalar $R_n$ from §1, and the shear removed is the same at that layer for this column as for the five included columns. The identity trace is represented in the other five by the alternating dependence, which is an exact pointwise statement on $H$. This is how one can extract a single alternating cap slot rather than three independent pair controls.

### Finite change of coordinates

Let $w'_n$ be the five reserved data in layer $n$. Use
$$
    z_*=\frac{u}{G},\quad G=1-\sum_{n=1}^N R_n,\qquad
    z_n=L_n^{-1}w'_n-R_n d_n z_*.
    \tag{6}
$$
There are $10N+1$ columns and as many data. This square transformation and its inverse are uniformly bounded for fixed large $N$. The reserved readings are exact. As before $|G|\gtrsim\log N$, $\sum_{n\ne0}|R_n|^2=O(1)$ and $\sum_{1\le|n|\le N}R_n=O(1)$ by pairing signs. For $w'=0$ the raw norm is $O(|u|/\log N)$. On **both** target caps the channel $e(\delta_g w_i)$ is exact since all the added vertical frequencies are integers. The identity permutation has output coefficient $u$; each other permutation has coefficient
$$
       \operatorname{sgn}(\pi)\,u\,\frac{\sum_{n=-N}^{-1}R_n}{G}
        =\operatorname{sgn}(\pi)\,u+O(|u|/\log N).
$$
All individual permutation sums are Bessel by restriction from the full cube, tensoring the remaining factors and using the finite channel matrix. Consequently on the target caps the aggregate $u$ error has norm $O(1/\log N)$ and the aggregate $w'$ contribution has norm bounded in terms of $N$.

## 5. Infinite choice and inversion

Enumerate the target slots of (2) and (3). At each step choose $K$ so late that all reserved slots of (1) are fresh. This is possible in §3 by the growing first square index and in §4 by the growing vertical index. No avoidance condition against the infinite family (1) is needed: the lower bound proved below implies distinctness automatically. The input space is initially indexed by formal columns.

All nontarget restrictions of the raw columns in §§3–4 are Bessel with bounds independent of $N$. Here nontarget means both halves of $H$, and every face except its own $B$, $C$ or pair $D_i$. Within each block on any such plane we have a uniform bound on the number of frequencies per unit ball, as follows. In §3 the varying frequency is along the target normal $x$ or $z$, with increments $2n$ and $q$, plus finitely many changes interchanging $j,k$. For $B$ the $x$ coordinate varies on every other face except possibly where $x=y$ merges it with one of those interchanged entries. On that face the other, free $z$ frequency separates columns of opposite interchange by $|j-k|\ge1$, and the $x=y$ frequency separates all columns of the same interchange. For $C$ the identical check uses $z$ and the exceptional face $y=z$, with free $x$. In §4 the free $w_i$ coordinate separates different layers on every nontarget face; inside one layer some permutations can have the same trace on a half of $H$, but the multiplicity is at most five, and distinct integer-frequency planar traces are separated. On $B$ and $C$ the same conclusion follows from their integer planar projections. Thus bounded multiplicity, rather than distinctness, suffices here. Between blocks require distance at least one from the finitely many earlier nontarget projected frequencies on each common nontarget plane. This is possible since every new nontarget projection goes to infinity with $K$. Use the bounded-patch estimate in §1 and then the uniform inverse reference bound.

Require the total Hilbert–Schmidt norm of the raw contributions to **other blocks' reserved slots**, together with the neglected same-block half-square errors in §3, to be at most $\tau>0$. At stage $l$ require the newly introduced entries in both directions to have total squared modulus $\le\tau^2 2^{-l}$. New columns against fixed old reserved readings tend to zero by Riemann–Lebesgue on both halves of $H$. Old columns have square-summable reference coefficients, so their readings at the escaping new reserved indices tend to zero, uniformly in any choices in §4. The neglected entries have the same decay by §3. These finite requirements are compatible with all the preceding choices.

The unreserved slots of $H$ now use their exact columns (1), with data $h'$. The direct sum of (5), (6) and this identity is an isomorphism with norms bounded in terms of $N$. In reference coordinates order the data as $(w',h',u)$. The synthesis after the coefficient change has block form
$$
 \begin{pmatrix}
 I+R_1 & 0 & R_2\\
 D & I & E\\
 B' & C' & I+E'
 \end{pmatrix}.
$$
The reserved rows are exact up to the above interaction estimate, giving $\|R_j\|\le C_N\tau$. The entries of (1) give exactly the identity in the middle column on the $H$ rows and $\|C'\|=O(1)$ independent of $N$. The blocks $D,B'$ are bounded in terms of $N$. By the raw gains, nontarget Bessel estimates and target error estimates, both $\|E\|$ and $\|E'\|$ are $O(1/\log N)$. These statements first hold on finite data and extend by boundedness.

First choose $N$ so large that $\|E'\|+\|C'\|\|E\|<1/2$. Then the bottom right two-by-two block is invertible by elimination, with Schur complement $I+E'-C'E$. Omitting $R_1,R_2$ gives an invertible lower block triangular operator, its inverse norm bounded in terms of $N$. Finally take $\tau$ sufficiently small for invertibility of the full map by perturbation. Composing with $U$ and undoing the input isomorphism proves the Riesz basis claim, in particular excluding all repeated ambient frequencies.

## Prior scope and a numerical check

[Iosevich–Lai–Liu–Wyman](https://arxiv.org/abs/1905.07032) proved Fourier-frame existence for surface measure on every polytope boundary. A frame need not be a basis. [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25) ask for exponential Riesz bases on polygonal boundaries; the [segment-union result](../s0452-riesz-segments-all/PROOF.md) addresses polygonal arclength. The present theorem concerns higher-dimensional boundary measure, with [parallelotope and transversal patch](riesz-parallelotope-carriers.md) and [triangular prism](riesz-triangular-prism.md) companions. A targeted search did not locate the tetrahedral basis theorem; priority remains provisional. The theorem does not address all polyhedral boundaries, all simplices, or any of the associated volume-measure questions.

[The numerical Toeplitz check](riesz-tetrahedron-box-toeplitz-check.py) evaluates both finite systems in §2 for $N=16,64,256$; it is an illustration, not a hypothesis or a proof certificate.
