# Absolute continuity of Galton–Watson effective conductance

**Theorem.** Let \(T\) be a Galton–Watson tree with a nonconstant, almost surely finite offspring number \(N\), where \(\mathbb EN>1\) and \(\mathbb EN^\lambda<\infty\) for some \(\lambda>0\). Give each edge unit conductance. Conditional on survival, the effective conductance \(C(T)\) from the root to infinity has an absolutely continuous law. The effective resistance \(1/C(T)\) also has an absolutely continuous law. Without conditioning, the only extra component is the extinction atom at zero for \(C(T)\). In particular the theorem applies to every nondegenerate supercritical finite-mean offspring law, including arbitrarily long unary stretches, extinction, and unbounded offspring. The assertion here is absolute continuity, not boundedness of the density.

This answers [Lyons–Pemantle–Peres (1997), Question 4.1](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=14) in the finite-mean nonconstant setting of their recurrence proof. The paper works with \(p_0=0\) and its \(\gamma\) variable below. Constant offspring \(N=k\ge2\) needs the expected exclusion: conductance is the deterministic \(k-1\). [Perlin (2001), thesis Chapter 1, Theorem 1](https://dspace.mit.edu/handle/1721.1/8673) proved absolute continuity with bounded density for his escape variable under bounded nonconstant offspring always at least two, using separated principal descendants and comparison to sums of small independent terms. In Remark 1 he indicates a belief that the restrictions can be removed, without giving an argument. We retain the separated terminal geometry but replace uniform escape/degree and pointwise interval inequalities by Möbius derivative control, a linearization only at an upper cut, and a summable \(L^1\) histogram comparison. The authors’ [later book, §17.10](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=605) also credits this restricted result and records the general density question. The author-hosted question and targeted primary searches did not locate a proof of this widened range; no unconditional priority certification is implied.

## 1. Recursion and the principal exponent

First suppose there are no leaves, \(N\ge1\) almost surely. Write \(X_v=C(T_v)/(1+C(T_v))\) for the escape/conductance variable of the tree of descendants at \(v\), where \(C(T_v)\) excludes the upper edge into \(v\). In particular for the root \(o\) we want the law of \(X_o\). Series and parallel combination give
\[
 f(s)=\frac{s}{1+s},\qquad X_v=f\left(\sum_{w\text{ child of }v}X_w\right),
 \qquad r_v=1-X_v=\frac{1}{1+\sum_wX_w}.                                      \tag{1}
\]
There is positive conductance almost surely in this no-leaf case: retaining the first \(\min(N,2)\) children makes a no-leaf finite-mean supercritical Galton–Watson subtree, to which the classical Galton–Watson transience theorem applies; use Rayleigh monotonicity. See [Lyons–Pemantle–Peres, pp.2–3](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=2) for the critical bias being the mean. Also \(C(T_v)\le N_v<\infty\) for every \(v\); hence \(0<X_v<1\). The law of \(X_o\) is nonconstant: if its value were the constant \(x>0\), (1) would force \(N\) constant. Thus \(\operatorname{Var}X_o>0\).

Use the usual ordered Ulam–Harris realization by independent offspring variables \(N_v\). For \(u\) an ancestor of \(v\), put
\[
 P(u,v)=\prod_{u\preceq w\prec v,\ w\text{ on the path to }v} r_w.
\]
The product uses the ancestors, excluding its terminal vertex. Along the principal ray (always the first child), the sequence of offspring counts and all side-subtree decorations consists of iid samples. The \(\log r_w\)'s are a shift-equivariant function of the future decorations, so are stationary and ergodic (one may use the one-sided iid shift). Set
\[
 a=\mathbb E[-\log r_o]\in(0,\infty),\qquad
 b=\tfrac12\mathbb E\log\min(N,2)>0.
\]
The moment condition makes \(\log(1+N)\) integrable, bounding \(-\log r_o\); positivity follows from \(X_o>0\). The ergodic theorem gives \(\log P(o,v_n)/n\to-a\) almost surely along this ray. We may also choose a next child uniformly among the first \(\min(N,2)\) for any prescribed initial number of levels and then follow the principal ray. The distribution of the successive conductances and degrees on this randomly chosen path is the same as on the principal ray of the same length. Indeed every choice is measurable from the number of children and a fresh independent index, and permuting this chosen child to position one leaves the joint law of the iid child subtrees unchanged. The variables in (1) are invariant under those permutations. This gives the same joint law by revealing the chosen ray recursively. In particular the first part's offspring counts along the ray are iid. The below-starting-vertex tree at the end of that first part is a fresh Galton–Watson tree; path sampling up to the vertex does not depend on its offspring or descendants.

## 2. Many separate typical paths, with summable failure

Fix small \(p,\nu,\varepsilon>0\) with
\[
 p<1/10,\quad (4a+\log2+1)p<a/20,\quad
 \nu<\min(bp/8,a/20),\quad \varepsilon<\nu/1000.                               \tag{2}
\]
For a large integer \(n\), take the middle level \(m=\lfloor pn\rfloor\), the starter level \(s=\lfloor\sqrt n\rfloor\), and \(L=n-m\); assume \(s<m<n\). Let \(U_m\) be the vertices at level \(m\) of the pruned tree that keeps the first \(\min(N,2)\) children at every step. For each \(u\in U_m\), write \(v(u)\) for its principal descendant at level \(n\) in the original tree. Different \(u\)'s have disjoint descendant trees. They will be candidate locations for independently resampled conductances. We show that, except with probability \(O(e^{-c\sqrt n})\), there are at least \(e^{\nu n}\) such \(u\) satisfying
\[
 |\log P(u,v(u))+aL|\le\varepsilon n,\qquad
 |\log P(o,v(u))+an|\le2\varepsilon n.                                         \tag{3}
\]

For a fresh tree rooted at a starter, consider uniform descent in its pruned tree for \(m-s\) levels to \(u\), then continuation by first children for \(L\) levels to \(v(u)\). The first descent gives a probability distribution on the finite set of candidate \(u\)'s for every tree. Along a random descent, the product \(P(\mathrm{starter},v(u))\) has the principal-ray law of length \(n-s\), and \(P(u,v(u))\) the principal law of length \(L\). By the ergodic result, their logs satisfy, with probability tending to one, the mean exponents \(-a(n-s)\) and \(-aL\) within error \(\varepsilon n\). The same two exponents hold on one event by a union bound. The random descent mass of \(u\) is the product of the inverse retained offspring counts on its first \(m-s\) steps. Its log is at most \(-b(m-s)\) with probability tending to one by the iid law of large numbers. Thus for a fresh starter the expected total descent mass of candidates obeying all three tests tends to one. With probability at least \(1/2\), for all sufficiently large \(n\), that mass is at least \(1/2\). Such a starter supplies at least \(\tfrac12 e^{b(m-s)}>e^{\nu n}\) tested candidates. This statement depends only on the tree of descendants of that starter.

There are at least \(1+\operatorname{Bin}(s,\mathbb P(N\ge2))\) vertices at depth \(s\) of the pruned tree in the sense of a samplewise lower bound with that binomial law: each branching on the first-child ray gives a distinct surviving second-child branch reaching level \(s\). Therefore there are at least \(c_1s\) starters except with probability \(O(e^{-c_2s})\). Conditional on all offspring above depth \(s\), the tested candidate events in the starter trees are independent. The failure of every starter is again \(O(e^{-c_3s})\). To control the prefix of each starter, for \(z\) in the pruned tree at depth \(s\) put \(A_z=\sum_{w\prec z}\log(1+N_w)\) on its ancestral path. Iterating the branching expectation gives
\[
 \mathbb E\!\sum_{z\text{ pruned},\,|z|=s} e^{\lambda A_z}
       =[\mathbb E\{\min(N,2)(1+N)^\lambda\}]^s<\infty .
\]
Hence all these prefix logs are at most \(\varepsilon n\) except with probability \(O(e^{-\lambda\varepsilon n/2})\) for large \(n\). Such a prefix has \(P(o,z)\in[e^{-\varepsilon n},1]\). Since \(as\le\varepsilon n\) for large \(n\), multiplying the successful starter's relative products by these prefix factors yields (3), as claimed. We only used a positive success probability for each starter, so no large-deviation rate for the ergodic averages is needed.

## 3. Exposing the exterior without selecting on the hidden variables

Expose first the tree through level \(m\) in the sense of revealing the offspring at depths \(<m\). Then \(U_m\) and the addresses of all \(v(u)\) are known: they append \(L\) first-child labels, always present. Reveal everything outside the terminal cones rooted at these vertices, including the side subtrees along each private path, but not the offspring or descendants of any \(v(u)\). Given this exterior, the variables \(X_{v(u)}\) are independent with the full \(X_o\) law. This follows directly by using independent offspring families at deterministic addresses given the initial exposure, and the terminal cones are disjoint.

For a private path from \(u\) to \(v(u)\), write \(g_u(x)\) for its output at \(u\) with \(X_{v(u)}=x\in[0,1]\) and fixed side subtrees. Each path step has the form \(x\mapsto(x+\sigma)/(1+x+\sigma)\) with \(\sigma\ge0\) fixed. Its matrix is \(\begin{pmatrix}1&\sigma\\1&1+\sigma\end{pmatrix}\), of determinant one. The product along the path has bottom row \((D_1,D_0)\), with \(D_0>0\) and \(0\le D_1/D_0\le L\): multiplying a row \((D_1,D_0)\) on the right by the next matrix gives \((D_1+D_0,D_0+\sigma(D_1+D_0))\), increasing the ratio by at most one, starting from zero. Thus
\[
 g'_u(x)=(D_1x+D_0)^{-2}=P_x(u,v(u))^2,\qquad
 \frac{g'_u(0)}{(1+L)^2}\le g'_u(x)\le g'_u(0).                                \tag{4}
\]
The product identity also follows by differentiating each step in (1).

In the exposed exterior, classify \(u\) as private-good when
\[
                   |\log\sqrt{g'_u(0)}+aL|\le2\varepsilon n .
\]
This is measurable without any hidden variable, and every \(u\) satisfying (3) is private-good for all large \(n\), by (4). Reveal the terminal cones of all vertices not private-good. The still-hidden variables are independent with their original law. Each of them can vary the level-\(m\) value at its own \(u\) by at most
\[
 E_n=\exp(-2aL+4\varepsilon n).
\]
There are at most \(2^m\) such private-good vertices, so the sum of absolute changes of all level-\(m\) values between two arbitrary assignments is at most \(B_n=2^m E_n\le e^{-a n}\) for large \(n\), by (2). Other level-\(m\) values are fixed. For each upper vertex, the change of its child-value sum is at most \(B_n\), recursively using \(|f'|\le1\) and the disjoint descendant paths up to the cut. Thus \(\log r_w=-\log(1+\text{child sum})\) changes by at most \(B_n\) at every upper vertex. Along any path through the first \(m\) levels the log of the product changes by at most \(mB_n\).

Set all still-hidden terminal values to zero provisionally. The full root-to-terminal product \(P^0(o,v(u))\) is now a measurable function of the exposed data. Choose as total-good the private-good \(u\)'s satisfying \(|\log P^0(o,v(u))+an|\le4\varepsilon n\). In a realization satisfying (3), every tested candidate (3) is in this class: the private log product changes by at most \(\log(1+L)\), and the upper log product at most \(mB_n\). Therefore the exposed-data event of having fewer than \(M=\lfloor e^{\nu n}\rfloor\) total-good candidates has probability \(O(e^{-c\sqrt n})\). If there are enough, choose the lexicographically first \(M\) such vertices, and reveal every remaining terminal cone except theirs. All choices have preceded revelation of the selected variables, and those variables retain the independent \(X_o\) law conditionally on the final exterior. In the new baseline (selected values zero, all others as exposed), the selected products \(P_i^*\) satisfy
\[
                    |\log P_i^*+an|\le5\varepsilon n                          \tag{5}
\]
for all large \(n\), since the second reveal changed only upper log products of selected paths, again by at most \(mB_n\). This argument does not condition on a favorable completion of any selected terminal cone.

## 4. Linearize only above the cut

With the final exterior fixed on its good event, each selected \(u_i\) supplies one random nonnegative lower increment
\(\Delta_i=g_{u_i}(X_{v(u_i)})-g_{u_i}(0)\le E_n\). Let \(F\) be the root value as a function of the level-\(m\) values using just the upper network, with the nonselected values fixed. At the baseline of zero lower increments let \(A_i=\partial_{u_i}F\), the square of the upper path product. Every entry of its Hessian on the intervening nonnegative coordinate region has absolute value at most \(2m\). Indeed \(\partial_{u_i}F\) is the product of \(m\) terms \(f'(\text{child sum})\) on the unique upper path; to differentiate a factor in another coordinate use \(|f''|\le2\) and the fact that the derivative of that child sum is either zero or the product of factors \(f'\le1\) along one path. Hence the true root value has the representation
\[
 X_o=F_{\rm base}+\sum_{i=1}^M Z_i+E,\quad Z_i=A_i\Delta_i,\qquad
 |E|\le m(ME_n)^2\le e^{-3an}=:d_n                                              \tag{6}
\]
for large \(n\), using (2). Only the upper \(m\) levels are linearized; the independent lower terms retain their full Möbius laws.

Put \(\tau=12\varepsilon\) and \(w_n=e^{-(2a-\tau)n}\). By (4) and (5), as a function of a single input \(X_{v(u_i)}\in[0,1]\), the derivative of \(Z_i\) lies in
\[
                   [e^{-(2a+\tau)n},e^{-(2a-\tau)n}]
\]
for large \(n\) (absorb \((1+L)^2\)). So \(Z_i\) has range length at most \(w_n\). Using the lower derivative on two independent inputs and the identity \(2\,\operatorname{Var}Y=\mathbb E(Y-Y')^2\), each variance is at least \(e^{-2(2a+\tau)n}\operatorname{Var}X_o\). The conditional standard deviation \(S\) of their independent sum therefore satisfies
\[
                   S\ge c_4 e^{-(2a-\nu/2+\tau)n}.                            \tag{7}
\]
All bounds are uniform on the good exterior event.

## 5. Summable adjacent histogram bounds imply absolute continuity

Let \(\mu\) be the law of \(X_o\), and let \(H_h\mu\) be the ordinary histogram density of a probability measure on the line, constant on each half-open mesh-\(h\) cell \( [jh,(j+1)h)\) with that cell's probability divided by \(h\). This is a linear operator. Put \(\beta=2a-\nu/4>0\). For a dyadic \(h=2^{-j}\) choose \(n=\lfloor j\log2/\beta\rfloor\) so \(e^{-\beta(n+1)}<h\le e^{-\beta n}\); both \(h,2h\) are within a fixed factor of \(e^{-\beta n}\). As \(j\to\infty\) this \(n\) is linear in \(j\).

Condition on the final exterior of Sections 3–4 at this \(n\). On a good exterior let \(G\) be the conditional normal law whose mean is \(F_{\rm base}+\sum_i\mathbb E(Z_i\mid\mathrm{exterior})\) and whose standard deviation is \(S\). Berry–Esseen for nonidentical independent summands gives a uniform distribution-function error at most \(C w_n/S\) for the sum with its offset: the total third absolute centered moment is at most \(w_n\sum_i\operatorname{Var}Z_i=w_n S^2\). From \(|E|\le d_n\) in (6), sandwich the true distribution function between those of the independent sum shifted by \(\pm d_n\). The Gaussian density is bounded by \(C/S\), so for the true conditional law \(\mu_{\rm ext}\),
\[
                   \sup_x|F_{\mu_{\rm ext}}(x)-F_G(x)|
                          \le C(w_n+d_n)/S.                                   \tag{8}
\]
The same bound holds for left limits, so it controls probabilities of the half-open histogram cells even before atomlessness is proved.

For \(A=e^{\nu n/32}\), consider the window of radius \(AS\) about the Gaussian mean. It meets \(O(1+AS/h)\) mesh-\(h\) bins. Summing (8) over the two endpoints of those bins, and using Chebyshev outside the window for the independent sum (the perturbation \(d_n\ll S\) has no effect on the order), gives
\[
 \|H_h\mu_{\rm ext}-H_hG\|_1
       \le C A(w_n+d_n)/h + C A^{-2} ,
\]
where we used \(h\ll S\). The same estimate holds at \(2h\). The Gaussian density \(g\) has \(\|g'\|_1=C/S\), and replacing it with a mesh average costs at most the mesh width times \(\|g'\|_1\) in \(L^1\) by the fundamental theorem of calculus on each cell. Thus \(\|H_hG-H_{2h}G\|_1\le C h/S\). By (2), (6), (7), and the chosen \(\beta\), each of \(A w_n/h,A d_n/h,A^{-2},h/S\) is \(O(e^{-c_5 n})\); specifically the relevant exponent gap without \(A\) is at least \(\nu/4-\tau>\nu/5\) for \(w_n/h\) and \(h/S\). This proves an exponentially small adjacent-scale \(L^1\) bound for the conditional law on every good exterior, with constants independent of that exterior.

On a bad exterior use the trivial bound \(2\). Averaging by linearity of the histogram and the triangle inequality gives \(\|H_h\mu-H_{2h}\mu\|_1=O(e^{-c_6\sqrt n})\) at dyadic \(h=2^{-j}\). The bounds are summable over all \(j\), so the histograms converge in \(L^1\) to a density. They also converge weakly to \(\mu\), since within each cell only a displacement of at most \(h\) is made; this identifies the density with the true law. In particular this step does not infer density solely from convergence to a Gaussian at one moving scale.

## 6. Survival conditioning and the scope

For an ordinary supercritical offspring law with \(\mathbb P(N=0)>0\), let \(q=\mathbb P(T\text{ survives})\in(0,1)\). On survival, retain just the vertices with infinitely many descendants (the infinite-descendant skeleton). By branching, the number of surviving child trees at each such vertex has the law of \(\operatorname{Bin}(N,q)\) conditional on being at least one, and the surviving child trees, given their labels, are independent copies of the tree conditioned on survival. Iterating proves that its skeleton is a no-leaf Galton–Watson tree. Its offspring mean is \(\mathbb EN>1\) since \(\mathbb P(\operatorname{Bin}(N,q)\ge1)=q\), and its \(\lambda\)-moment is bounded by \(\mathbb EN^\lambda/q\). It is nonconstant because \(q\in(0,1)\) and there is positive original probability of at least two children, allowing both one and two surviving children with positive probability. Finite discarded subtrees carry no current to infinity, so the effective conductance is that of the skeleton. The no-leaf proof applies. On extinction the conductance is zero. Finally \(x\mapsto x/(1-x)\) and \(x\mapsto(1-x)/x\) are smooth diffeomorphisms on \(0<x<1\) to their positive ranges; they preserve absolute continuity. No offspring moment beyond some positive power was used.

[The companion](galton-watson-conductance-no-moment.md) removes the offspring moment assumption.
