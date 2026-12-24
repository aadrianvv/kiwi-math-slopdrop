# Rigidity of one-dimensional particle equilibria for nonhomogeneous decreasing forces

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. Statement and prior scope

[Georgakopoulos–Kolountzakis, *On particles in equilibrium on the real line*, Proc. AMS 145 (2017), 3501–3511, Problem 1](https://arxiv.org/pdf/1604.01649#page=1) ask whether every infinite equilibrium under a strictly decreasing repulsive force has equal consecutive gaps. The theorem below gives an affirmative answer for a broad class of possibly nonhomogeneous forces. It does not cover every decreasing force, and it uses absolute convergence of the forces, not a principal value.

**Theorem.** Let \(F:(0,\infty)\to(0,\infty)\) be strictly decreasing and \(C^1\). Define the local multiplicative envelope
\[
 K(R)=\sup_{R/4\le x\le 4R}(-F'(x)).
\]
Assume
\[
 \int_1^\infty F(R)\,dR<\infty,\qquad
 \int_1^\infty R K(R)\,dR<\infty .
\tag{1}
\]
Let \(X\subset\mathbb R\) be locally finite with at least two particles, and suppose for each \(x\in X\) that the two one-sided forces \(\sum_{y<x}F(x-y)\) and \(\sum_{y>x}F(y-x)\), summed over \(X\), are finite and equal. Then \(X=\alpha\mathbb Z+\beta\) for some \(\alpha>0,\beta\in\mathbb R\). Conversely each such progression is an equilibrium.

In particular (1) admits **every eventually convex** positive strictly decreasing \(C^1\) force that is integrable at infinity, with no restriction on its behavior near zero. Indeed \(-F'\) is then eventually nonincreasing, so \(K(R)=-F'(R/4)\) for large \(R\) and \(\int^\infty R(-F'(R))\,dR<\infty\) by integration by parts. It also admits forces with integrable tail and eventually bounded upper logarithmic slope \(-RF'(R)/F(R)\), since then \(R K(R)\le C F(R/4)\) for all large \(R\). Thus examples include exponential and stretched-exponential forces, shifted and mixed inverse powers, bounded or singular short-range forces, and nonconvex smooth forces of bounded upper logarithmic slope. No global gap bounds and no uniform *lower* logarithmic slope are assumed.

The full pure-power case \(F(r)=r^{-s}\), \(s>1\), is already known: [Ferudun, arXiv:2610.06944v1, Theorem 1.2](https://arxiv.org/pdf/2610.06944#page=2) covers \(1<s\le2\) (including Benjamini's explicitly inverse-square question), and [the November 2026 trureturing formalization](https://the-omega-institute.github.io/trureturing-mdbook/Problems/op-ferudun2610s2.html) covers all \(s>2\). We use the gap harmonicity and reciprocal transform of the former and the induced reciprocal-gap sublevel idea of the latter. The new estimate compares each pair with continuous cells in the original or reversed configuration, giving induced recurrence for nonhomogeneous kernels under (1). The cited pure-power results do not establish this force-law class. A targeted search did not locate a prior nonhomogeneous result with these hypotheses.

## 2. Set up the induced reciprocal-gap network

The set has no leftmost or rightmost particle, since at either one the force from the other side is strictly positive. Local finiteness lets us enumerate its points increasingly as \(a_i\), \(i\in\mathbb Z\), with \(a_i\to\pm\infty\) at the two ends. Set \(g_i=a_{i+1}-a_i>0\), \(u_i=1/g_i\), and, for \(i\ne j\),
\[
 D_{ij}=|a_j-a_i|,\qquad D'_{ij}=|a_{j+1}-a_{i+1}|.
\]
Let \(c_{ij}=(F(D_{ij})-F(D'_{ij}))/(D'_{ij}-D_{ij})\) if the distances differ. When they agree take \(c_{ij}=(F(D_{ij})-F(2D_{ij}))/D_{ij}>0\); this choice never affects the gap equation and avoids a possible zero derivative. Subtraction of the forces at \(a_i\) and \(a_{i+1}\), with shifted summation indices, gives \(\sum_{j\ne i}c_{ij}(g_j-g_i)=0\), absolutely convergently: the summands with sign are precisely differences of the two absolutely convergent force sums, since for \(j>i\), \(D'_{ij}-D_{ij}=g_j-g_i\), and for \(j<i\) both signs reverse. Therefore the symmetric weights
\[
 b_{ij}=g_i g_j c_{ij}>0
 \quad\text{satisfy}\quad
 \sum_{j\ne i}b_{ij}(u_j-u_i)=0
\tag{2}
\]
absolutely. We will only need finite total incident conductances in the induced sublevel networks, not in the full network.

If the reciprocal gaps are nonconstant, choose a real \(t_0>0\) for which \(U=\{i:u_i<t_0\}\) is nonempty and proper. On \(U\) all \(g_i>\varepsilon:=1/t_0\). For \(i\in U\), the contribution of all \(j\notin U\) to (2) is strictly positive. Thus \(u|_U\) is positive and strictly superharmonic on the induced conductances, once their row sums are finite. If \(U\) consists of one index, (2) is already impossible. We prove that the induced network is recurrent in all other cases, which also makes strict superharmonicity impossible.

## 3. Cell comparison without assuming gap ratios

The key is to compare the differences of a cutoff at \(i,j\) in *both* configurations, the one with positions \(a_i\) and the shifted one with positions \(a_{i+1}\). Denote the increasing rank on \(U\), relative to any anchored \(i_0\in U\), by \(k(i)\in\mathbb Z\); its image is an interval of integers, possibly one-sided or finite. Take \(f_N(i)=(1-|k(i)|/N)_+\). Along this induced order \(f_N\) has total variation at most 2, has finite support and value 1 at \(i_0\). For \(i<j\) in \(U\), both \(D=a_j-a_i\) and \(D'=a_{j+1}-a_{i+1}\) are at least \(\varepsilon(k(j)-k(i))\): each includes at least that many selected gaps, using respectively the selected indices in \([i,j)\) and \((i,j]\). Hence
\[
 |f_N(i)-f_N(j)|\le\min\{1,\min(D,D')/(\varepsilon N)\}.
\tag{3}
\]

Consider first oriented pairs \(i<j\) in \(U\) with \(D\le D'\). We claim that, with \(L=\min(g_j,D)\) and \(B(R)= K(R)+F(R/2)/R\),
\[
 b_{ij}\ \le C \int_{a_i}^{a_i+g_i/2}\int_{a_j}^{a_j+L}B(v-w)\,dv\,dw
\tag{4}
\]
for a numerical \(C\). Throughout this rectangle \(R=v-w\) lies in \([D/2,2D]\), because \(D\ge g_i\). If \(D'\le2D\), use the mean-value estimate for the secant (or its definition at equality): the derivative is tested at distances in \([D,2D]\subset[R/4,4R]\). Since \(D'\ge g_j\), the right cell length \(L\) is at least \(g_j/2\), which proves (4) in this case. If \(D'>2D\), then \(D'-D> D'/2\) and \(g_j\le D'\), so \(b_{ij}\le2g_i F(D)\). Also \(g_j=D'-D+g_i>D\), hence \(L=D\). In the cell \(F(D)/D\le2 F(R/2)/R\); compare its integral with the product length \(g_iD/2\) to prove (4). Pairs with \(D>D'\) are treated by **reflecting and reindexing**, taking \(\widetilde a_n=-a_{-n}\), \(\widetilde U=\{-i-1:i\in U\}\), and the same cutoff values on corresponding gaps. The first distance of the reflected pair is \(D'\) and the shifted distance is \(D\); the weights, the induced variation and (3) are unchanged.

For the first orientation, across any cut of \(U\) between consecutive selected indices with last left index \(i_*\), the rectangles in (4) are disjoint and have \(w\le a_{i_*+1}\le v\). Disjointness holds also with the shortened \(i\)-dependent right cells because they are contained in the original disjoint intervals \([a_j,a_{j+1}]\). All have \(v-w\ge\varepsilon/2\). With \(L_N=1/(\varepsilon N)\) we therefore have the uniform cut bound
\[
 \sum_{\substack{i\ \text{left},\, j\ \text{right}\\D\le D'}}
 b_{ij}\min(1,L_N D)
 \ \le C\int_{\varepsilon/2}^{\infty} R B(R)\min(1,2L_N R)\,dR .
\tag{5}
\]
Indeed \(\min(1,L_N D)\le\min(1,2L_N(v-w))\), and at fixed \(R=v-w\) the set of \(w\) for which \(w\le a_{i_*+1}\le w+R\) has length \(R\). The same bound without the minimum proves finite capacity of each cut; include the other orientation by reflection. In particular each vertex has finite total induced conductance, by the two cuts immediately before and after it (one is enough at an endpoint). The integral in (5) tends to zero by dominated convergence, since \(R B(R)\) is integrable on \([\varepsilon/2,\infty)\) by (1) and compact continuity. This estimate does not depend on the number or physical diameter of selected gaps in the cutoff.

The squared difference of two cutoff values is bounded by the minimum in (3) times the sum of the absolute cutoff increments across the intervening induced cuts. Sum (5) over those cuts with weights given by the absolute increments, whose total is at most 2. Apply the reflected calculation to the other orientation. We get
\[
 \mathcal E_U(f_N)=\sum_{i<j,\ i,j\in U} b_{ij}(f_N(i)-f_N(j))^2\ \longrightarrow\ 0.
\tag{6}
\]
The usual Dirichlet criterion now proves recurrence on \(U\): for a finitely supported \(f\) equal to one at \(i_0\), its energy is at least the incident conductance at \(i_0\) times the escape probability from \(i_0\). This follows by taking a finite region containing the support and comparing \(f\) to the hitting probability of \(i_0\) before exit, which minimizes energy with those boundary values. Finite \(U\) is recurrent directly. From (2), positive \(u\) on this induced recurrent irreducible chain is superharmonic. Stopping its nonnegative supermartingale at the first hit of any vertex \(j\) gives \(u_i\ge u_j\), because the hit is almost sure; reversing \(i,j\) gives equality. This contradicts the strictly positive outside contribution in (2). All gaps are therefore equal. Finally (1) and monotonicity give \(\sum_{m\ge1}F(\alpha m)<\infty\) for each \(\alpha>0\), so a progression has equal finite forces by symmetry.
