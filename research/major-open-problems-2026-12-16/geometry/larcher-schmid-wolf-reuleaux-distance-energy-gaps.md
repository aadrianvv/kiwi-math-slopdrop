# Reuleaux distance energy has six genuine corner gaps

Let $X$ be the boundary of the Reuleaux triangle of width one, with Euclidean distance. For a finite signed measure put $U_\mu(x)=\int|x-y|\,d\mu(y)$ and $I(\mu)=\int U_\mu\,d\mu$. Write $M^+$ for the maximum over probabilities and $M$ for the supremum over signed measures of mass one. The unique maximizing probability $\mu$ has an open interval of zero mass on **each side of every vertex**, with the vertex as one endpoint of the interval. Its potential is nonconstant, and the rendezvous value satisfies
\[
r(X)<M^+(X)<M(X).
\]
We do not determine the size of the gaps, the vertex atomic masses, the two energies or the exact rendezvous value. This does not address the separate conjecture that $X$ maximizes $r(Y)/\operatorname{diam}Y$ over all plane continua.

**Original targets and prior.** Wolf, *On the average distance property and certain energy integrals*, Ark. Mat. 35 (1997), [Example 3, printed p.395](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7689-11512_2007_Article_BF02559976.pdf#page=9), explicitly conjectures $r(X)=M^+(X)$ (his notation $M$ is probability energy). Larcher–Schmid–Wolf, *On the approximation of certain mass distributions appearing in distance geometry*, Acta Math. Hungar. 87 (2000), 295–316, [DOI](https://doi.org/10.1023/A:1006773702255), Example 1, conjectured full support, as documented in [Finch 2026, §6, pp.10–11](https://arxiv.org/pdf/2612.01755#page=11). Finch's numerical gaps and his local differential and corner kernel observations (§§4.2–4.4) are credited; Finch expressly leaves rigorous nonconstancy and positivity of $M-M^+$ open [§7 items 1 and 4](https://arxiv.org/pdf/2612.01755#page=12). The proof below uses no numerical gap or approximate optimizer. The new steps are an exact sign estimate for the entire reflected kernel, a supercritical Hardy inequality at the corner, and a free-boundary exclusion of support accumulating there.

## 1. Arc equation

Existence follows by compactness, and uniqueness by strict conditional negative definiteness of Euclidean distance (Björck). For example, project to lines and use $I(\sigma)=-2\int_{\mathbb R}\sigma((-\infty,x])^2\,dx$ in dimension one for compactly supported signed measures of mass zero; the average of these energies is a positive multiple of the plane energy. Equality implies vanishing of every projected signed measure by continuity and then of the measure by Fourier uniqueness. First variation gives $U_\mu\le M^+$ on $X$, with equality on the support. Uniqueness gives all dihedral symmetries. There is some mass outside the vertices: otherwise symmetry gives weight $1/3$ at each vertex, whose potential at an arc midpoint is $(1+4\sin(\pi/12))/3>2/3=I(\mu)$.

Put $O=(0,0)$, $A=(1,0)$, $B=(1/2,\sqrt3/2)$ and $L=\pi/3$. The arc centered at $A$ is $x(s)=(1-\cos s,\sin s)$, $0\le s\le L$. Write $y(t)$ for reflection of $x(t)$ in the bisector of $OA,OB$; it runs from $O$ to $A$. The third arc is $z(t)=(\cos t,\sin t)$ from $A$ to $B$. Each arc, parametrized from either endpoint, carries the same finite measure $\nu$ on $(0,L)$, symmetric under $t\mapsto L-t$. Endpoint atoms are treated separately.

On the first open arc, distributionally,
\[
(\partial_s^2+1/4)U_\mu(x(s))=2\nu+E(s)\,ds,
\quad E(s)=\frac{\mu\{A\}}4+\int_0^L (K(s,y(t))+K(s,z(t)))\,d\nu(t),
\quad K(s,p)=\frac{(1-|p-A|^2)^2}{4|x(s)-p|^3}. \tag{1}
\]
Indeed the same-arc kernel $2|\sin((s-t)/2)|$ gives $2\delta_t$; the two endpoint atoms on that arc are annihilated in its interior. For any off-arc point $p$, writing $r^2=1+a^2-2a\cos(s+c)$ with $a=|p-A|$ and differentiating gives $r''+r/4=(1-a^2)^2/(4r^3)$; the remaining vertex $A$ gives $1/4$. The cross kernels are smooth in the interior, locally uniformly in the source point. In particular on an interval where $U_\mu=M^+$, $\nu$ has the nonnegative smooth density $f(s)=(M^+/4-E(s))/2$.

## 2. Positive reflected corner contrast

Let $\eta$ be $\nu$ restricted to $(0,L/2)$, with half the mass at $L/2$ if there is such an atom. By reflection one can integrate all four points
\[
y(t),\ y(L-t),\ z(t),\ z(L-t)
\]
against $d\eta(t)$ for $0<t\le L/2$. Let $D(s,t)$ be the sum of their four contrasts $K(0,p)-K(s,p)$, where $K(0,p)$ uses $x(0)=O$. There exist $\delta>0$ and $a>1/4$ such that, for $0<s<\delta$,
\[
D(s,t)\ \ge\ 2a\,t^{-1}\min(1,s/t)\quad(0<t<\delta),\qquad
D(s,t)>0\quad(\delta\le t\le L/2). \tag{2}
\]

Here are both estimates. Put $u=2\sin(t/2)$, $v=2\sin((L-t)/2)$, $b=1-u^2$ and $c=1-v^2$. The vertical coordinate of both neighboring points $y(t),y(L-t)$ is $-uv/2$. Their distances from $O$ are $u,v$, and the numerator factors $1-|p-A|^2$ are $c,b$, respectively. At $z(t),z(L-t)$ the distances from $O$ are both one, and their factors are $b,c$. Since $\partial_s|x(s)-p|^{-3}|_{s=0}=3p_2/|p|^5$, the derivative of the sum of the four contrasts, divided by $3/4$, is
\[
c^2 v\left(\frac1{2u^4}-\cos((L-t)/2)\right)
+b^2 u\left(\frac1{2v^4}-\cos(t/2)\right).
\]
For $t\le L/2$, $c'=2\sin(L-t)\ge1$, so $c\ge t\ge u$. Also $v\ge u$, $v\le1$, and $u^2\le2-\sqrt3<1/3$. The first term is at least $u(1/(2u^2)-u^2)$ and the second at least $-u/2$. Their sum is strictly positive. Compactness gives positivity of $D(s,t)$ for small $s$ uniformly on any compact subinterval of $0<t\le L/2$.

For $s,t$ both small, the leading term in $D$ is the contrast from $y(t)$. In fact
\[
|x(s)-y(t)|^2=u^2+2(1-\cos s)(1-y_1(t))+uv\sin s.
\]
Thus for arbitrary fixed $\epsilon>0$ and all sufficiently small $s,t>0$, uniformly even when $s/t$ is unbounded, the quotient by $u^2$ is at least $1+(1-\epsilon)(s/t+(s/t)^2)$. Also $c^2/(4u^3)\sim3/(4t)$. The function
\[
J(q)=1-(1+q+q^2)^{-3/2}
\]
is increasing and concave on $[0,\infty)$ by two derivatives, so $J(q)\ge (1-3^{-3/2})\min(1,q)$. Concavity of $r\mapsto 1-(1+r)^{-3/2}$ bounds the effect of replacing $q+q^2$ by $(1-\epsilon)(q+q^2)$ by a factor $1-\epsilon$. The other three contrasts, whose distances stay away from zero, total $O(s)$ uniformly for $s,t$ small. Relative to $t^{-1}\min(1,s/t)$ this error is $O(\max(s,t)^2)$, both for $t\le s$ and for $t\ge s$. Finally $(3/8)(1-3^{-3/2})>1/4$. Choose a slightly smaller $a>1/4$, then choose a local square small enough for its estimate. Use the already proved compact-interval estimate outside the local $t$ range; if necessary shrink the $s$ range separately. Equivalently, (2) holds for a fixed sufficiently small $t$ cutoff $\delta$ and $0<s<s_0\le\delta$, which is all that will be needed. When shrinking the cutoff in a later application, the formerly local contrasts remain strictly positive.

## 3. No initial arc lies in the support

Suppose some $(0,d)$ on the first arc is contained in the support. Then the density relation from (1) holds there. Since $E(s)\le M^+/4$, positivity and Fatou's lemma show $E(0)<\infty$ when obtained by the same kernel at $s=0$; in particular $\int_0^{d'} f(t)/t\,dt<\infty$ for small $d'>0$, using $K(0,y(t))\sim3/(4t)$. In fact $E(s)\to E(0)$: for $0\le s\le L/2$, the distance to $y(t)$ is at least $|y(t)|$ by the displayed squared-distance identity ($y_1\le1$ and $y_2\le0$), and all other contributions are uniformly bounded near the endpoint. Thus $f(s)$ has a limit at zero, necessarily zero by nonnegativity and the integrability of $f(t)/t$.

Subtracting the corner value in (1), using (2) and the nonnegativity of the remaining contrasts, gives for sufficiently small $s$
\[
f(s)\ge a\left(\int_0^s f(t)\frac{dt}{t}
+s\int_s^e f(t)\frac{dt}{t^2}\right)=a\,g(s),\qquad 0<s<e,
\]
with a fixed $e>0$ chosen within the assumed full-support interval and the uniform $s$ range. The function $g$ is strictly positive there (full support precludes vanishing of $f$ on any open subarc), $g''=-f(s)/s^2$, and hence $g''+ag/s^2\le0$. Under $s=e^{-x}$, $w(x)=g(s)/\sqrt{s}$ obeys $w''+(a-1/4)w\le0$ on a half-line. No positive function can satisfy this: it is strictly concave, would cross zero if its derivative ever became negative, and a nonnegative derivative would imply $w''\le-(a-1/4)w(x_0)<0$ for all $x\ge x_0$. Contradiction.

## 4. In fact there is an initial gap

Write $H(s)=M^+-U_\mu(x(s))\ge0$ and $F(s)=M^+/4-E(s)$, so (1) gives $H''+H/4=F\,ds-2\nu$. Suppose support points with $s>0$ accumulate at zero. Then $H(0)=0$ and $H'(0+)=0$. The one-sided derivative exists by dominated convergence of the distance difference quotients, bounded by one; even a source atom at $O$ has a one-sided derivative. The zeros converging to zero force that derivative to vanish.

By Fatou, $\limsup_{s\downarrow0}F(s)\le M^+/4-E(0)$, allowing $E(0)=+\infty$ at first. If this upper bound were negative, $H''\le-c_0\,ds$ near zero for some $c_0>0$, since $H\ge0$ and $\nu\ge0$. This contradicts $H(0)=H'(0+)=0$ and $H\ge0$ (apply concavity to $H+c_0s^2/2$). Consequently $E(0)<\infty$ and $F(0):=M^+/4-E(0)\ge0$. The same distance domination now gives $E(s)\to E(0)$. Moreover (2) and nonvertex mass give $F(s)-F(0)=\int D(s,t)\,d\eta(t)>0$ for every sufficiently small $s>0$.

Any open gap $(l,r)$ between two support points in that small interval is impossible: $H$ is continuous, nonnegative, zero at $l,r$, and solves $H''+H/4=F>0$ inside the gap. Multiplication by $\sin(\pi(s-l)/(r-l))$ and integration by parts gives a nonpositive integral on the left, since $(\pi/(r-l))^2>1/4$, and a positive one on the right. The integration by parts is valid up to the endpoints since $F$ is smooth locally and bounded on the closed interval, hence the interior solution has one-sided $C^2$ extensions. Thus every point between any two sufficiently small positive support points is also in the support. Accumulation would imply an initial full-support arc, contrary to §3. Hence there exists a positive-length initial open arc disjoint from the support. Dihedral symmetry gives all six.

Finally if the potential were constant, the smooth density equation on all initial arcs would give the same contradiction as §3: either $f$ is not identically zero near zero, or the positive contrast from the nonvertex mass directly forces it to be positive there. More explicitly the proof gives $f(s)\to0$ and then $2f(s)=\int D(s,t)\,d\eta(t)>0$ for all sufficiently small $s$, so the Hardy inequality again applies. Thus $U_\mu(x)<M^+$ at some point $x$. Signed mass-one perturbation $\mu+\epsilon(\mu-\delta_x)$ has larger energy for small positive $\epsilon$ by its positive first variation. And Wolf's equality criterion in the 1997 paper says $r(X)=M^+(X)$ iff a probability has constant potential, in which case it must be the unique energy maximizer. Equivalently, by minimax $r(X)=\max_\lambda\min_X U_\lambda$, and equality to $M^+$ would force the maximizing $\lambda$ to have $M^+\le I(\lambda)\le M^+$ and hence $\lambda=\mu$, an impossibility. This proves both strict inequalities.
