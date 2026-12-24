# The unbalanced convex hull and reflection, uniformly up to an absolute factor

Research draft. Proposed proof, pending independent review. Companion to [the balanced case](PROOF.md), which gives a better constant at $a=b=1/2$.

Let $a,b\ge0$, $a+b=1$, $N=n+1$, and for any convex body $K\subset\mathbb R^n$ write
$$
 f_a(p)=|\operatorname{conv}(a(K-p),b(p-K))|.
$$
If $g_K$ is its centroid, then
$$
 \boxed{\quad
 \frac{f_a(g_K)}{|K|}
 \le \frac1{|K|^2}\int_K f_a(p)\,dp
 \le \min\left\{1,\frac4{\sqrt{Nab}}\right\}.
 \quad} \tag{1}
$$
Use the bound $1$ at $ab=0$. This is within an absolute factor of the conjectured bound for the **minimum** over centers, uniformly even when $a$ varies with $n$. Indeed [Artstein-Avidan, Einhorn, Florentin and Ostrover, Conjecture 1.2 and Lemma 2.1](https://arxiv.org/pdf/1408.2135) propose the value for a centered simplex,
$$
 \binom n k a^k b^{n-k},\qquad Na-1\le k\le Na,\quad 0\le k\le n.
$$
It is the largest atom of $\operatorname{Bin}(n,a)$ and is $\gtrsim\min(1,1/\sqrt{Nab})$ by Chebyshev on an interval of radius $2\sqrt{nab}$ (or directly at the endpoints). The centered simplex value is also its minimum by convexity and symmetry. The uniform bound $1$ itself, even pointwise for $p\in K$, is known from their Theorem 1.5. We do not assert their exact conjecture.

## 1. Scaled cones

Use the balanced proof's polytope notation $D,z,B,C,G,h$. Assume $a,b>0$. The gauge of
$$
 C_a=\operatorname{conv}(a(K,1),-b(K,1))
$$
is
$$
 G_a(w)=\min_{u-v=w,\ u,v\in D}\left(\frac{z u}a+\frac{z v}b\right)
 =\frac{G(w)+(b-a)z w}{2ab}.
$$
In particular the minimizing pairs and cones of linearity do not depend on $a$. Denote its gradient off the walls by $h_a=(h+(b-a)z)/(2ab)$.

Let $X,Y\in D$ be independent with joint density
$$
 (ab)^{-N}B^{-2}\exp[-z X/a-z Y/b].
$$
Write $W=X-Y$. Given $w$ take any minimizing pair $u,v$; the translate $X=u+q,Y=v+q$ with $q\in D$ is allowed on the fiber $W=w$. Consequently
$$
 d\mu_a(w,q)= (ab)^{-N}B^{-2}e^{-G_a(w)-z q/(ab)}
 \mathbf1_D(q)\,dw\,dq
$$
has mass $\delta(a)=N!|C_a|/B=N|C_a|/|K|\le1$: its marginal in $w$ is bounded by the density of $W$.

For a cone of linearity $i$, denote the mass of this part of $\mu_a$ by $\delta_i(a)$. Under the normalized measure, $h_a$ has the cone law of $C_a$ and, independently, $q=ab\,s(p,1)$ with $s$ of mean $N$ independent of uniform $p\in K$. Put
$$
 r_i(p)=\tfrac12(1+h_i(p,1))\in[0,1],
$$
where $h_i$ is the corresponding **unscaled** trace of $h$. Thus $h_a(q)=s(r_i(p)-a)$ on that piece. The projection calculation in §2 of the balanced proof, valid also without symmetry because the boundary still covers the projection twice, gives
$$
 \frac{f_a(p)}{|K|}=\frac1{2ab}\sum_i\delta_i(a)|r_i(p)-a|.
 \tag{2}
$$
It proves convexity. The signed sum $\sum_i\delta_i(a)(r_i(p)-a)$ vanishes by balance of surface normals (equivalently integrate the gradient of $e^{-G_a}$). Since $|x-a|\le a(1-x)+b x$ for $0\le x\le1$, (2) gives $f_a(p)/|K|\le\delta(a)\le1$ on $K$.

For later use set
$$
 A(a)=2Nab\frac{\mathbb E_p f_a(p)}{|K|}
 =N\sum_i\delta_i(a)\mathbb E_p |r_i(p)-a|
 =\int |h_a(w)(q)|\,d\mu_a(w,q), \tag{3}
$$
where $h_a(w)(q)$ means evaluation of the covector at $w$ on the vector $q$.

## 2. The jump bound and a moving parameter

Let $\lambda=\log(a/b)$, so $\partial_\lambda a=ab$. Write $\mathbb E_a$ for expectation with the full law of $X,Y$. Use the flow
$$
 X'=bX,\qquad Y'=-aY,\qquad W'=V=bX+aY
$$
at fixed $a$, and introduce
$$
 \begin{split}
 T&=h_a(w)(aX+bY)-z W,\quad w=W,\\
 R&=z X/a+z Y/b-G_a(W)\ge0,\\
 L&=(b/a)z X-(a/b)z Y-N(b-a).
 \end{split}
$$
The divergence of the flow weighted by the full density, divided by that density, is $-L$. The score $\partial_\lambda\log(\text{density})$ at fixed inputs is $L$. Off the walls,
$$
 T'=ab G_a(W)-z V=-ab R.
$$

Take $\phi(t)=\max(-1,\min(1,t/d))$ with a fixed $d>0$. Exactly as in §§3–4 of the balanced proof the sum of wall fluxes is
$$
 J=\mathbb E_a[L\phi(T)+ab R\phi'(T)]\ \ge\
 \int \phi(P)P\,d\mu_a,\qquad P=h_a(w)(q). \tag{4}
$$
Here are the details changed by scaling. For a wall with unit normal $\nu$ in the direction $h_{a,+}-h_{a,-}$ the flux is $\nu\cdot V$ times the jump of $\phi(T)$, integrated in $(w,Y)$ against the density using wall area in $w$. This is nonnegative since $(aX+bY)-V=(a-b)W$ is tangent to the wall. At $W=w$ on that wall, each trace satisfies $h_{a,\pm}u=z u/a$, $h_{a,\pm}v=-z v/b$ for any minimizing $u,v$. Therefore on the translate $X=u+q,\ Y=v+q$, the flux reduces to $\nu\cdot q$ times the jump of $\phi(h_a(w)(q))$. After restriction these terms sum to the right side of (4) by integration by parts in $w$ along the constant $q$. The conical boundaries are tangent to the flow and exponential decay justifies truncation, as before. Also $\mathbb E_a R\le N$: the same fiber translation at any positive radial increment shows the ratio of the density of $W$ to $e^{-G_a}$ is nondecreasing on each ray, giving $\mathbb E_a G_a(W)\ge N$.

While the primes above kept $a$ fixed, differentiate next in $\lambda$ at fixed inputs. Since $\partial_\lambda h_a=-(b-a)h_a-z$ in the fixed fan,
$$
 \partial_\lambda T=-(b-a)T-abR.
$$
Consequently, for $M(\lambda)=\mathbb E_a\phi(T)$,
$$
 J=M'(\lambda)+\mathbb E_a[((b-a)T+2ab R)\phi'(T)].
$$
Differentiation is valid on compact parameter intervals by exponential domination and the fixed fan; the clipping levels are null for the linear functions on each piece. Using $|T\phi'(T)|\le1$ and $|P|-\phi(P)P\le d/4$ gives
$$
 A(a)\le M'(\lambda)+1+\frac{2Nab}d+\frac d4. \tag{5}
$$

## 3. Recovering a pointwise estimate

Fix $\lambda_0$, with parameters $a_0,b_0$. Set $d=\sqrt{Na_0 b_0}$ and assume $d\ge1$, since otherwise (1) already follows from (2). Denote uniform averaging on $|\lambda-\lambda_0|\le1/(2d)$ by a bar. Since $|\partial_\lambda\log(ab)|\le1$, throughout the interval $Nab\le e^{1/2}d^2$. As $|M|\le1$, (5) gives
$$
 \overline{A(a)}\le(2+1+2e^{1/2}+1/4)d. \tag{6}
$$

Each $\delta_i(a)$ is a nonnegative sum of monomials $c\,a^j b^{N-j}$ with $c$ independent of $a$: triangulate the corresponding facet of $C$ with its own vertices and take pyramids from zero. Scaling each generating ray to the boundary of $C_a$ multiplies a simplicial volume by $a^j b^{N-j}$ if there are $j$ top vertices. These scaled pyramids still tile the part of $C_a$ in that cone, since the fan has not changed; the mass factor $N!/B$ is unchanged.

Every such nonzero monomial has log second derivative $-Nab$ in $\lambda$. Taylor's lower bound followed by Jensen, averaging symmetrically so the linear term disappears, gives
$$
 \overline{\delta_i(a)}\ \ge\ \exp(-e^{1/2}/24)\,\delta_i(a_0).
$$
Now the absolute value in (3) may vanish *inside* the averaging interval. Rather than dividing by it we use $|r_i(p)-a|\ge |r_i(p)-a_0|-|a-a_0|$ and $\sum\delta_i(a)\le1$. Thus
$$
 \overline{A(a)}
 \ \ge\ e^{-e^{1/2}/24} A(a_0)-N\overline{|a-a_0|}
 \ \ge\ e^{-e^{1/2}/24}A(a_0)-e^{1/2}d/4,
$$
using $\partial_\lambda a=ab$ and $\overline{|\lambda-\lambda_0|}=1/(4d)$. Together with (6) this gives $A(a_0)\le8d$ (use $e^{1/2}<5/3$ and $e^{5/72}<11/10$). Divide by $2d^2$ in (3), obtaining (1).

The endpoints $ab=0$ are immediate since the translated copy of $K$ contains zero for every $p\in K$. Hausdorff approximation as in the balanced proof removes the polytope hypothesis.
