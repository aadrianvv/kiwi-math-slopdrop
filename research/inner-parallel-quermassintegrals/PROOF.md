# A single-body classification of relative inner-parallel differentiability

## 1. Problem

Let $K\subset\mathbb R^n$ be nonempty compact convex and let $E\subset\mathbb R^n$ be compact convex with nonempty interior. Write $r=r(K;E)$ for the largest $s\ge0$ such that some translate of $sE$ lies in $K$. The inner and outer parallel family is
$$
 K_\lambda=\begin{cases}
  K\ominus(-\lambda)E=\{x:x+(-\lambda)E\subset K\},&-r\le\lambda\le0,\\
  K+\lambda E,&\lambda\ge0.
 \end{cases}
$$
Use $W_i(L;E)=V(L[n-i],E[i])$, so that
$$
        |L+zE|_n=\sum_{i=0}^n\binom ni W_i(L;E)z^i,\qquad z\ge0.
$$
Put $W_i(\lambda)=W_i(K_\lambda;E)$. For $0\le p\le n-1$, membership of $K$ in $\mathcal R_p$ means
$$
           W_i'(\lambda)=(n-i)W_{i+1}(\lambda)
             \qquad(0\le i\le p,\ -r\le\lambda<\infty),
 \tag{1}
$$
using a right derivative at the initial endpoint. The identities are automatic on the outer branch by the polynomial rule.

[Hernández Cifre and Saorín Gómez, *Isoperimetric relations for inner parallel bodies*, Definition 4.2 and following paragraph](https://arxiv.org/pdf/1910.05367#page=8) specify the classification problem and state: “The cases $p=1,\ldots,n-3$ remains open.” The original three-dimensional Bol–Hadwiger problem was settled earlier. For comparison, the same authors' [*On differentiability of quermassintegrals*, Theorems 1.1–1.4](https://webs.um.es/mhcifre/preprints/saorin%20dif_quermass.pdf#page=3) gives the top class for arbitrary $E$, necessary conditions on closures of extreme directions for regular strictly convex $E$, and a characterization for tangential bodies. Their [*Differentiability of quermassintegrals: a classification of convex bodies*, Theorem 1.1 and Corollary 1.1](https://webs.um.es/mhcifre/preprints/saorin%20rbeta.pdf#page=3) treats $\mathcal R_{n-2}$ for regular strictly convex $E$ by a cap-body criterion, completing the original three-dimensional classification.

## 2. Static criterion

If $r=0$, every class condition holds by the outer formula. Suppose $r>0$. Form the following two compact convex sets in $\mathbb R^{n+1}$:
$$
       M=\{(x,s): s\ge0,\ x+sE\subset K\},\qquad D=E\times\{0\}.
$$
The first set has interior: a copy $x_0+rE\subset K$ gives $x_0+(r-s)E\subset K_{-s}$ for $0<s<r$. Equivalently $M$ is the intersection of $s\ge0$ and the halfspaces $u\cdot x+s h_E(u)\le h_K(u)$ over unit $u$, where $h$ denotes the support function. For $0\le i\le n$ write
$$
        \nu_i=S(M[n-i],D[i];\cdot)
$$
for the mixed area measures in dimension $n+1$. Define the open subset of the unit sphere
$$
          \mathcal U=\{(v,a)\in S^n : v\ne0,\ a>h_E(v)\}.
$$

**Theorem.** For every $0\le p\le n-1$ and every such $E$,
$$
          \boxed{\qquad K\in\mathcal R_p
                 \quad\Longleftrightarrow\quad
          \operatorname{supp}\nu_i\cap\mathcal U=\varnothing
                               \quad (0\le i\le p).\qquad}
 \tag{2}
$$
This geometric classification is a test on the mixed area measures of one fixed pair. It neither tests derivatives nor quantifies over the inner parallel members. No smoothness or strict convexity hypothesis on $E$ is used. The criterion is not an enumeration of shapes by a finite list of constructions.

## 3. Interval defects

All $W_i$ are continuous on $[-r,0]$. Indeed one may translate $E$ to put zero in its interior without affecting the quermassintegrals (the inner members are then translated individually). The inner members become nested. They vary continuously in Hausdorff distance, by interpolation with a translate of the inscribed $rE$ before the terminal parameter, and by nested compact intersection at the terminal parameter. Mixed volumes are continuous even at lower-dimensional bodies.

For $-r\le c<d\le0$ and $i<n$ put
$$
   \mathcal D_i(c,d)=W_i(d)-W_i(c)-
                  (n-i)\int_c^d W_{i+1}(\lambda)\,d\lambda .
$$
These defects are additive in intervals and nonnegative. Indeed
$K_{\lambda+h}\supset K_\lambda+hE$ for $h>0$ staying on this branch. Monotonicity, multilinearity and positivity of mixed volumes give
$$
      W_i(\lambda+h)-W_i(\lambda)
        \ge \sum_{j=1}^{n-i}\binom{n-i}j h^j W_{i+j}(\lambda)
        \ge (n-i)h W_{i+1}(\lambda).
$$
Sum over partitions and pass to the Riemann integral. Thus $\mathcal D_i(-r,0)=0$ forces all subinterval defects to vanish. By the fundamental theorem of calculus this is equivalent to the derivative identity (1) for that $i$, including the right derivative at $-r$ and the left derivative at $0$ matching the outer formula. Conversely, (1) immediately gives zero defect since its right side is continuous.

## 4. Flux through the lifted body

Use the original $E$ and $M$, without requiring any centering. For $z\ge0$, set $M_z=M+zD$ and let $S_z$ be its ordinary surface area measure. Its horizontal slice at height $s\in[0,r]$ is $K_{-s}+zE$. Its horizontal bottom and top have respective $n$-volumes $|K+zE|_n$ and $|K_{-r}+zE|_n$. In particular the top volume is interpreted as zero if the slice has lower dimension; for $z>0$ the top is full-dimensional even when $K_{-r}$ is not.

At a regular boundary point $(x,s)$ of $M_z$ with nonvertical unit normal $(v,a)$ we have $0<s<r$, since at either endpoint there is already a vertical supporting normal. For $0<h<s$ and every $e\in E$, the point $(x+he,s-h)$ belongs to $M_z$, by the inclusion in §3. Taking the support inequality gives $a\ge h_E(v)$. Hence $S_z$ is concentrated on the two vertical poles and the set of nonvertical directions with $a\ge h_E(v)$, since regular points have full boundary measure.

By the divergence theorem applied to the constant vertical field, the two horizontal caps account for the vertical flux outside the nonvertical normals. In terms of $S_z$,
$$
 \int_{v\ne0}a\,dS_z(v,a)
                       =|K+zE|_n-|K_{-r}+zE|_n.
 \tag{3}
$$
Indeed the surface area measure at each pole equals the $n$-dimensional measure of its supporting face; if this face has lower dimension it contributes zero. By the first mixed-volume identity and Fubini on the slices,
$$
 \begin{aligned}
 \int_{v\ne0} h_E(v)\,dS_z(v,a)
   &=\int h_D\,dS_z=\frac d{dz}|M+zD|_{n+1}\\
   &=\frac d{dz}\int_0^r |K_{-s}+zE|_n\,ds .
 \end{aligned} \tag{4}
$$
Here $h_D(v,a)=h_E(v)$ vanishes at both poles. The differentiation follows simply by polynomial expansion, also at zero from the right.

Define $\gamma(v,a)=(a-h_E(v))_+$ for $v\ne0$ and zero at the poles. This bounded nonnegative Borel function is positive exactly on $\mathcal U$. Subtract (4) from (3) and use the nonnegativity on the lateral normals. The mixed area measure expansion and the slice polynomial give
$$
 \begin{aligned}
  \sum_{i=0}^n \binom ni z^i\int\gamma\,d\nu_i
     &=\int\gamma\,dS_z\\
     &= |K+zE|_n-|K_{-r}+zE|_n
                   -\frac d{dz}\int_0^r |K_{-s}+zE|_n\,ds\\
     &=\sum_{i=0}^{n-1}\binom ni z^i\,\mathcal D_i(-r,0).
 \end{aligned} \tag{5}
$$
Indeed $S_z=\sum_{i=0}^n\binom ni z^i\nu_i$ is an identity of finite measures in dimension $n+1$, while $(i+1)\binom n{i+1}=(n-i)\binom ni$ in the differentiated slice polynomial. The top degree cancels because $W_n=|E|_n$ at both endpoints. Mixed volumes and mixed area measures with lower-dimensional arguments here are the ordinary continuous extensions, equivalently obtained by adding shrinking balls to those arguments before taking the usual polynomial identities. In particular the measure identity holds on Borel sets, not just for continuous integrands.

Comparing coefficients gives **individual** identities
$$
       \mathcal D_i(-r,0)=\int\gamma\,d\nu_i \qquad(0\le i<n).
$$
Each integral is nonnegative because each mixed measure is nonnegative, not merely because the polynomial takes nonnegative values. It vanishes exactly when the corresponding measure gives no mass to $\mathcal U$, equivalently when its support misses this open set. The interval argument in §3 proves (2). $\square$
