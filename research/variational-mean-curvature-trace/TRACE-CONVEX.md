# Convex domains: canonical inner curvature and the sharper Hölder threshold

A corollary and refinement of [TRACE.md](TRACE.md). For comparison, [Schütt's dissertation, Theorem 5.33](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12509/1/Dissertation.pdf#page=146) provides the general sufficient exponent range also for convex domains. The critical exponent for convex $C^{1,\alpha}$ sets differs from that for arbitrary $C^{1,\alpha}$ domains in [TRACE-ENDPOINT.md](TRACE-ENDPOINT.md).

## 1. Canonical inner curvature versus existence of a global VMC

Let $K\subset\mathbb R^d$ be a compact convex body with interior, $d=m+1\ge2$. Write $h(K)$ for the Cheeger constant. For $\lambda>h(K)$ use the closed convex minimizer $C_\lambda$ of $P(E)-\lambda|E|$ over $E\subset K$ and put
$$
                 H_K(x)=\inf\{\lambda>h(K):x\in C_\lambda\}
                                  \quad (x\in K).
$$
We use [Alter–Caselles, Theorem 3 and Remarks 2.4–2.5](https://benasque.org/2007pde/talks_contr/072cheeger8.pdf#page=6) for uniqueness up to null sets, convexity, nestedness, volume continuity above the Cheeger value and convergence to $K$. The sign here is nonnegative. Put $C_\lambda=\varnothing$ below the Cheeger value. For the known level-set construction and calibration principles see also [Schmidt–Schütt, §§3.2–3.4](https://arxiv.org/pdf/2610.24224#page=13) and the references there.

**Theorem.** For every $1<p<\infty$,
$$
 H_K\in L^p(K)
 \quad\Longleftrightarrow\quad
 K\text{ has a global VMC in }L^1\cap L^p(\mathbb R^d)
 \quad\Longleftrightarrow\quad
 \nu\in W^{(p-1)/(p+1),\,p+1}(\partial K).
 \tag{C1}
$$
One may take a compactly supported global VMC agreeing on $K$ with $H_K$. The assertion is **not** that the zero extension is itself global for all measurable competitors.

The value
$$
 F(\lambda)=\inf_{E\subset K}\big(P(E)+\lambda|K\setminus E|\big)
$$
is Lipschitz, $F(0)=0$, with derivative $|K\setminus C_\lambda|$ almost everywhere by the slope of an active affine function. For almost every $\lambda$ that volume is $|\{H_K>\lambda\}|$ by nestedness and continuity. Also $F(\lambda)\to P(K)$ by $P(C_\lambda)\le F(\lambda)\le P(K)$ and lower semicontinuity. Hence
$$
   \int_K H_K=P(K),\qquad
   \int_K(H_K-\lambda)_+=P(K)-F(\lambda)
                    \le\int_K(G-\lambda)_+
 \tag{C2}
$$
for any global VMC $G$, by applying (1) of TRACE to subsets of $K$. Integrating against $\lambda^{p-2}\,d\lambda$ proves that global existence implies canonical integrability.

For all finite-perimeter $S\subset K$ one has
$$
                             P(S)\ge\int_S H_K .
 \tag{C3}
$$
Indeed take a partition $0=\lambda_0<\cdots<\lambda_N=R$ avoiding $h(K)$ and the chain $S_i=S\cap C_{\lambda_i}$, then append $S_{N+1}=S$. Minimality at $\lambda_i$ using $C_{\lambda_i}\cup S_{i+1}$ and perimeter submodularity give
$$
              P(S_{i+1})-P(S_i)\ge\lambda_i |S_{i+1}\setminus S_i|
                                      \qquad(0\le i\le N).
$$
Summing and taking the mesh to zero gives $\int_S\min(H_K,R)$ as lower bound, by definition of $H_K$. Let $R\to\infty$.

Convex bodies are outward minimizing for bounded competitors: $P(A)\ge P(K)$ for bounded finite-perimeter $A\supset K$. Indeed in each direction the directional variation of $\mathbf1_A$ is at least twice the measure of the corresponding orthogonal projection of $K$ by slicing into lines; convexity gives equality for $K$. Integrate over unit directions. Thus $P(E)\ge P(E\cap K)$ for bounded $E$ by submodularity. With (C3) this gives (1) of TRACE for the zero extension of $H_K$ against bounded competitors, sufficient for the local necessity proof there. Therefore $H_K\in L^p(K)$ implies the normal condition. TRACE gives a compactly supported global $G$ under that condition. Finally, replace its values on $K$ by $H_K$: apply (C3) to $E\cap K$ and global minimality for $G$ to $E\cup K$, then use submodularity and $\int_KH_K=P(K)$. This proves (1) for the replacement even for unbounded competitors, proving (C1).

## 2. Weak endpoint for convex Hölder boundaries

**Theorem.** If $\partial K$ is $C^{1,\alpha}$, $0<\alpha<1$, put
$$
                              p_c=\frac{2}{1-\alpha}.
$$
Then $H_K\in L^{p_c,\infty}(K)$ and there exists a compactly supported global VMC in weak $L^{p_c}$ agreeing with $H_K$ on $K$. In particular there is strong integrability for every $1\le p<p_c$. In every dimension $d\ge2$ this exponent is sharp even in the sense that there is a convex $C^{1,\alpha}$ body with no strong $L^{p_c}$ global VMC.

For the positive statement use the construction of TRACE §§2–4 with the following improvement. On each convex subgraph patch $f$ is concave, so $g=\nabla f$ is locally of bounded variation. Indeed the negative Hessian is a positive semidefinite matrix of measures, by distributional concavity in each direction and polarization. Its trace is locally finite and controls all entries. The cutoff extensions in that construction have $g$ globally of bounded variation as well as $\alpha$-Hölder, with both bounds uniform after smooth mollification.

Using the notation from TRACE §3, on each bounded base $U$ we have, uniformly in the mollification,
$$
 a_r+b_r\le C r^\alpha,\qquad
                  \int_U (a_r+b_r)^2\le C r^{1+\alpha}
                    \qquad(0<r\le1).
 \tag{C4}
$$
The first bound follows by comparing with $g(x)$ in the weighted variance. For the second use
$$
       \int_{\mathbb R^m}|g(x-z)-g(x)|^2 dx
                \le C |z|^\alpha\int|g(x-z)-g(x)|dx
                \le C' |z|^{1+\alpha}
$$
by the bounded variation translation estimate. Integrate against $\varphi_r$ and include the $r^2$ term in $a_r^2$. Minkowski in $L^2(U)$ gives the estimate for $b_r$ by integrating $u^{(1+\alpha)/2}\,du/u$.

The local divergence is bounded by $C(a_r+b_r)/r$, and the transverse Jacobian by $C a_r$. Hence for large $\lambda$ an exceedance requires $r<R_\lambda=(C/\lambda)^{1/(1-\alpha)}$ and $a_r+b_r\ge c\lambda r$. Its measure in the chart is at most
$$
           C\int_0^{R_\lambda}\!\int_U
                    \frac{(a_r+b_r)^2}{\lambda r}\,dx\,dr
              \le C'\lambda^{-1}R_\lambda^{1+\alpha}
              \le C''\lambda^{-p_c}.
$$
Pass to the weak limit of divergences in any fixed $L^p$ with $1<p<p_c$ on bounded charts as in TRACE §4. The uniform weak endpoint bound passes as well: it implies $\int_A|H|\le C|A|^{1-1/p_c}$ uniformly for all measurable $A$ there by layer cake, and this inequality is weakly closed by testing against bounded functions supported in $A$. Apply it to level sets of the limit. Gluing finitely many fields adds only bounded cutoff errors, giving the global $G$. By (C2), $\int_K(H_K-\lambda)_+\le C\lambda^{1-p_c}$ for large $\lambda$, hence $|\{H_K>2\lambda\}|\le C\lambda^{-p_c}$. The replacement following (C3) proves the stated choice of global curvature.

## 3. A sharp convex example

Put $\rho=2^{-1/\alpha}<1/2$. Let $\mu$ be the probability measure of the two-branch Cantor construction on $[0,1]$ retaining at each end the subinterval of relative length $\rho$, with equal masses. At level $k$ the $2^k$ intervals have length $L=\rho^k$ and mass $2^{-k}=L^\alpha$. The distribution function $v(t)=\mu((-\infty,t])$ is $\alpha$-Hölder: an interval of length between $\rho^{k+1}$ and $\rho^k$ meets at most a bounded number of level $k$ intervals by separation. Put $u(t)=\int_0^t v(s)\,ds$. For large $R$ define
$$
       K=\{(x,z)\in\mathbb R^m\times\mathbb R:
                           |x|^2+z^2+u(x_1)\le R^2\}.
$$
This is a convex body with $C^{1,\alpha}$ boundary since the strictly convex defining function is $C^{1,\alpha}$ and has nonzero gradient on that level. On a fixed box containing $[0,1]\times[-1,1]^{m-1}$ in its interior the upper graph is $f(x)=\sqrt{R^2-|x|^2-u(x_1)}$. Differentiating in $x_1$ gives on the box
$$
       |\partial_1 f(x+h)-\partial_1 f(x)|
                  \ge c|v(x_1+h_1)-v(x_1)|-C |h|.
$$

For each large $k$, take $2L\le h_1\le 3L$ and $|(h_2,\ldots,h_m)|\le L$. If $[a,a+L]$ is a level $k$ interval, take $a-L/2\le x_1\le a$ and $(x_2,\ldots,x_m)\in[-1,1]^{m-1}$. In dimension $m=1$ omit the other coordinates. The resulting $x$ sets are disjoint up to boundaries, of combined measure at least $cL^{1-\alpha}$. Then $[x_1,x_1+h_1]$ covers the whole Cantor interval, so the gradient difference is at least $c'L^\alpha$ for all large $k$. The $h$ sets have measure at least $c L^m$ and are disjoint across $k$ by their first coordinates. Thus the contribution per level to the base seminorm in TRACE for $p=p_c$ is at least
$$
             c\,\frac{L^{1-\alpha}L^m L^{\alpha(p+1)}}{L^{m+p-1}}
                    = c L^{2-p(1-\alpha)}=c .
$$
The sum diverges. By (C1) there is no strong $L^{p_c}$ global VMC and $H_K\notin L^{p_c}(K)$.
