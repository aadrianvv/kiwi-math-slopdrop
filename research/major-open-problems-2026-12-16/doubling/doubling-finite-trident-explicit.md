# Explicit finite-trident exclusion under small negative Ollivier curvature

Companion to [the rough interval theorem](doubling-hyperbolic-rough-interval.md) and its [weighted stability extension](doubling-hyperbolic-weight-stability.md). This replaces their qualitative limit/no-three-ends step by a finite quantitative argument. It does not assert the unrestricted doubling conjecture.

## 1. Statement

Let \(P\) be a reversible Markov kernel on a connected undirected support graph, with positive off-diagonal entries at least \(0<\eta\le1/2\), and reversible measure \(m\) scaled into \([\Lambda^{-1},\Lambda]\). Let \(D\) bound the support degree (one may take \(\lfloor1/\eta\rfloor\)); we use graph distance. Write \(Q=(I+P)/2\) and \(\Delta=P-I\). Fix an integer \(B\ge0\), and set
\[
 b=2B,\quad M=4B+1,\quad V_B=(D+1)^{B+1},\quad
 q=(1-\eta)\eta^M,
\]
\[
 r=b+2+\left\lceil \frac{16\Lambda^2 V_B}{q}\right\rceil,\qquad
 \varepsilon_*=\frac{q}{32(r+3b+1)}.
\]
If \(W_1(Q_x,Q_y)\le1+\varepsilon_*\) on every support edge, then no set \(S\) of diameter at most \(B\) has three components of \(G\setminus S\) each reaching distance at least \(r+B\) from \(S\). The claim applies to finite and infinite graphs and includes exact nonnegative curvature.

For the hyperbolic stability theorem one first chooses its explicit mesoscopic growth threshold and a bag bound using (1) of the weighted stability note and the stopped-chain proof. Then apply the displayed \(\varepsilon_*\) for this bag bound, reducing the allowed defect if necessary. This makes both the small-negative threshold and the rough interval additive constant effective. The fixed-degree, fixed-thinness unweighted theorem also gets effective constants, taking \(\eta=1/D,\Lambda=D\) for \(D\ge2\).

## 2. A contracting finite-core boundary flow

Fix \(0<\varepsilon\le\varepsilon_*\) dominating the actual curvature defect; one can simply use \(\varepsilon_*\) in this proof. Suppose the three arms exist. Join a fixed vertex of \(S\) to each other one by a shortest path and let \(K\) be the union of \(S\) and those paths. It lies in a radius-\(B\) ball about that vertex, has \(|K|\le V_B\), and has **internal** diameter at most \(b\). In each original component with a far point at distance \(\ge r+B\) from \(S\), choose the component of \(G\setminus K\) containing that point; it reaches distance \(\ge r\) from \(K\). These three components are distinct. Denote the third one by \(Z\).

For any partition \(G=X\sqcup K\sqcup Y\) with \(X,Y\) unions of off-core components, use the signed extremal extension
\[
 S_{X,Y}g(x)=
 \begin{cases}
  \max_{k\in K}(g(k)-d(x,k)),&x\in X,\\
  g(x),&x\in K,\\
  \min_{k\in K}(g(k)+d(x,k)),&x\in Y.
 \end{cases}
\]
This is the finite-core extension operator of [Hua–Münch, §3.1](https://arxiv.org/pdf/2105.11887#page=8). For completeness it is nonexpanding in sup norm and preserves pointwise ordering by its extrema formulas. If \(g\) is 1-Lipschitz on \(K\) in the ambient distance, the two McShane extensions separately are 1-Lipschitz alongside \(K\). Between \(x\in X,y\in Y\), choose a core point on a shortest path for the upper bound on \(Sg(y)-Sg(x)\); the reverse bound follows from \(g(k)-g(l)\le d(k,l)\le d(k,x)+d(x,y)+d(y,l)\) for any \(k,l\in K\). Hence \(Sg\) is 1-Lipschitz on the full graph.

On the complete space of 1-Lipschitz \(g\) on the finite core, consider
\[
 T(g)=\frac{(Q S_{X,Y}g)|_K}{1+\varepsilon}.
\]
It maps this space into itself, since the assumed \(W_1\) bounds on edges give \(\operatorname{Lip}(QSg)\le1+\varepsilon\) globally, and it is a sup-contraction with factor \((1+\varepsilon)^{-1}\). Its fixed point supplies \(f=S_{X,Y}g\) with
\[
                     \Delta f=2\varepsilon f\qquad\text{on }K. \tag{1}
\]
All evaluations are local expectations of finite support; \(f\) need not be bounded at infinity. Unlike the exact salami argument, no assertion of global harmonicity or control of a far boundary is needed.

## 3. Flux controls the core Laplacian

Suppose \(X,Y\) each reach depth \(r\) from \(K\). For any saturated ascent edge \(f(v)-f(u)=1\), the \(W_1\) hypothesis gives
\[
                  \Delta f(v)-\Delta f(u)\le2\varepsilon. \tag{2}
\]
Any \(x\in X\) has a saturated ascent path toward \(K\) of length at most \(d(x,k)\), where \(k\) attains its extension maximum: on the geodesic toward this \(k\), the lower bound from that same \(k\) forces equality in the 1-Lipschitz bound until the first core point. Likewise, reaching \(y\in Y\) from a minimizing \(k\) gives a saturated ascent from \(K\). In both cases the length is at most \(d(x,K)+b\) for a point \(x\), by the diameter of \(K\).

Let \(g_{\max}=\max_K f\), \(g_{\min}=\min_K f\), so their difference is at most \(b\). For the finite set \(A_X=\{x\in X:f(x)>g_{\max}-r\}\), each chosen maximizing core point is at distance \(<r\), and (2) yields \(\Delta f(x)\ge\min_K\Delta f-2\varepsilon r\). The set contains at least \(r-b-1\) vertices by following an arm's geodesic to \(K\) through distances \(1,\ldots,r-b-1\). Summing with \(m\)-weights,
\[
 m(A_X)(\min_K\Delta f-2\varepsilon r)
 \ \le\ \sum_{x\in A_X} m(x)\Delta f(x)\ \le\ m(K).
\]
The right inequality is boundary flux: edges leaving \(A_X\) within \(X\) have nonpositive \(f\)-contributions, no edge joins \(X\) with \(Y\), and edges to \(K\) carry at most their conductance by Lipschitz continuity. For \(A_Y=\{y\in Y:f(y)<g_{\min}+r\}\) the reverse reasoning gives \(\max_K\Delta f\ge-2\varepsilon r-m(K)/m(A_Y)\). By (1) the oscillation of \(\Delta f\) on \(K\) is at most \(2\varepsilon b\), so
\[
       |\Delta f|\le E:=2\varepsilon(r+b)+\frac{\Lambda^2 |K|}{r-b-1}\qquad\text{on }K. \tag{3}
\]

## 4. Flipping one arm forces a contradiction

Choose a partition \(X_1,Y_1\) with two of the large components, including \(Z\), in \(Y_1\), and the other in \(X_1\). The second partition flips only \(Z\) to \(X_2\). Both partitions have a depth-\(r\) arm on each side. Let \(f_1,f_2\) be the two functions from (1), and shift \(f_2\) by a constant so \(w=f_1-f_2\) is nonnegative on \(K\) and zero at some \(u\in K\). Laplacian estimates are unaffected by this shift. On unchanged components \(w\ge0\) by extension monotonicity. On \(Z\) the upper extension of \(f_1|_K\) dominates the lower extension of \(f_2|_K\) because \(f_1\ge f_2\) on \(K\) and the upper and lower extensions of a single boundary function satisfy that order. Thus \(w\ge0\) everywhere. At any \(z\in Z\),
\[
                w(z)\ge 2d(z,K)-b.
\]

Take \(v\in Z\) at distance \(b+1\) from \(K\), and join \(u\) to \(v\) using an internal core path and then a shortest path out to \(v\). The length is at most \(M\), and all vertices off the core along it are in \(Z\) at depth at most \(b+1\). On that part of \(Z\), the old positive and new negative saturation paths have lengths at most \(2b+1\), so by (2)–(3),
\[
 \Delta w\le 2E+4\varepsilon(2b+1)
     = 4\varepsilon(r+3b+1)+\frac{2\Lambda^2 |K|}{r-b-1}
     \le q/4.
\]
The same bound holds on \(K\) directly by (3). At a path vertex \(x\) with next vertex \(y\), \(w\ge0\) and ellipticity imply \(\eta w(y)\le w(x)+q/4\). Iterating from \(w(u)=0\) gives \(w(v)\le (q/4)\eta^{-M}/(1-\eta)=1/4\). But the opposite signs on \(Z\) force \(w(v)\ge b+2\). This proves the theorem.

The published salami theorem gives the qualitative infinite-end rigidity. The finite estimate here instead uses its extremal extension idea with a damped heat fixed point, flux on bounded levels and explicit propagation of a defect. It does not require the global salami construction or its recurrence and uniqueness results. No priority claim is made without a targeted check.
