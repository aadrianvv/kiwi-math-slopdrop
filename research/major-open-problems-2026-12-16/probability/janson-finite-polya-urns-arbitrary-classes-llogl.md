# Strong growth laws for arbitrary finite nonnegative Pólya urns at the L log L endpoint

[Svante Janson, *Almost sure and moment convergence for triangular Pólya urns*, EJP 31 (2026), paper 75](https://doi.org/10.1214/26-EJP1531), first circulated in 2024. The [published version](https://uu.diva-portal.org/smash/get/diva2:2081252/FULLTEXT01.pdf) leaves general finite color graphs to future work in Remarks 1.12 and 2.3 (pp. 5, 9), and asks in Remark 2.1 (p. 7) whether \(L\log L\) replacements suffice instead of \(L^p\), \(p>1\). The theorem below extends the almost-sure first-order Theorems 1.8 and 4.1 simultaneously in both directions, in the full nonnegative-replacement class. It does not assert convergence of discrete-time moments or treat urns with subtraction. The continuous-time embedding is Athreya–Karlin's; classical irreducible cases are prior. Janson's triangular theorem, the balanced deterministic coordinate-growth results of [Dasgupta–Maulik](https://arxiv.org/abs/1010.5348), and [Zhang, Theorem 2.3](https://arxiv.org/pdf/2204.04810#page=7) (linear proportions under a strictly positive Perron right eigenvector) are also prior. Here no balancing, triangularity or strictly positive global Perron eigenvector is required.

A close classical antecedent is [Kesten–Stigum (1967)](https://doi.org/10.1016/0022-247X(67)90155-2) on discrete-generation integer multitype branching processes: the two equally growing irreducible classes and their logarithmic moment endpoint are already there, as discussed in [Asmussen (1974), §3](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1974/preprint_1974_-_no_5_asmussen__s_ren_-_some_convergence_rates_for_supercritical_branching_processes.pdf#page=13). See also [Dhounchak–Kavitha (2019), §§2–3](https://arxiv.org/abs/1907.00160) for scalar and two-class branching growth. The scope here is a single proof for arbitrary finite class graphs, real masses, and the exact discrete urn clock under the stated moment condition, not a first two-class branching theorem.

## 1. Model and conclusions

There are finitely many colors, with real initial masses \(x_i\ge0\), fixed activities \(a_i\ge0\), and \(a\cdot x>0\). At draw \(n+1\), choose color \(i\) with probability \(a_iX_{n,i}/(a\cdot X_n)\) and add a fresh independent nonnegative vector \(\xi_i\), whose entries are real. Assume \(\mathbb E[\|\xi_i\|_1\log(e+\|\xi_i\|_1)]<\infty\) for each active color. Define the row-to-column mean drift matrix
\[
B_{ij}=a_i\mathbb E\xi_{ij}\quad(a_i>0),\qquad B_{ij}=0\quad(a_i=0).
\]
Discard colors not reachable from an initially positive color by edges \(B_{ij}>0\); their masses stay zero. Write \(C,D\) for the strongly connected classes of this remaining graph. Separate the diagonal blocks \(B_C\) and the off-diagonal blocks \(B_{DC}\); \(D\to C\) below means \(D\ne C\) and \(B_{DC}\ne0\). Let \(\gamma_C\) be the Perron value of \(B_C\), permitting a zero singleton. Define in topological order
\[
\lambda_C=\max\big(\{\gamma_C\}\cup\{\lambda_D:D\to C\}\big),\qquad
d_C=\max\Big(\{0:\gamma_C=\lambda_C\}\cup\{d_D+\mathbf1_{\gamma_C=\lambda_C}:D\to C,\ \lambda_D=\lambda_C\}\Big).
\tag{1}
\]
Equivalently, \(\lambda_C\) is the largest class Perron value which can feed \(C\), and \(d_C+1\) is the greatest number of classes with that value along one path ending at \(C\). Write \((\lambda_i,d_i)=(\lambda_C,d_C)\) for \(i\in C\).

For the standard continuous embedding (color \(i\) draws at instantaneous rate \(a_i X_i(t-)\)), almost surely and in \(L^1\)
\[
e^{-\lambda_i t}(1+t)^{-d_i}X_i(t)\longrightarrow W_i,\qquad 0<W_i<\infty\ \text{a.s.},
\tag{2}
\]
jointly over all reachable colors. Let \((\lambda,d)\) be the lexicographically largest \((\lambda_i,d_i)\) among those with \(a_i>0\), and let \(A_*=\sum_{i:a_i>0,\;(\lambda_i,d_i)=(\lambda,d)}a_iW_i>0\). For \(\lambda>0\) set \(r_i=\lambda_i/\lambda\); the exact discrete-draw asymptotic is
\[
X_{n,i}\sim W_i(\lambda/A_*)^{r_i}\lambda^{r_i d-d_i}\,
 n^{r_i}(\log n)^{d_i-r_i d}\qquad\text{a.s.}
\tag{3}
\]
Every passive color inherits its exponential rate from an active ancestor, unless its rate is zero. Thus \(\lambda_i\le\lambda\) always. If \(\lambda=0\), all \(\lambda_i=0\), all the \(W_i\) are deterministic, and instead
\[
X_{n,i}\sim W_i\big((d+1)/A_*\big)^{d_i/(d+1)}\,n^{d_i/(d+1)}
\quad\text{a.s.}
\tag{4}
\]
In a triangular urn the classes are singletons, so (1), (3), and (4) reduce to Janson's published exponents, including the \(a_i=0\) convention for the draw clock.

## 2. Embedding and normalized martingale convergence

Represent mass by finitely many mass fragments at each finite time. A type \(i\) fragment of mass \(m\) carries an independent Poisson clock of rate \(a_i m\); at a ring it stays alive and creates new fragments with masses \(\xi_{ij}\) of each type \(j\). A deterministic split into pieces at birth changes no aggregate transition rate; future descendant trees from different fragments are independent. The total rate and mean added mass are bounded by a constant times the current total mass. Stop at first mass above \(K\); stopped first-moment Gronwall gives \(\mathbb E\|X(t\wedge\tau_K)\|_1\le\|x\|_1e^{c t}\), and hence \(\mathbb P(\tau_K\le t)\le\|x\|_1e^{c t}/K\). Infinitely many draws with bounded mass in finite time are impossible by the bounded clock rate. Thus the construction is nonexplosive, its first moments are finite, and compensating the jumps gives
\[
X(t)=x+\int_0^t X(s)B\,ds+M(t),\qquad
\mathbb E X(t)=xe^{tB}.
\tag{5}
\]
Zero-vector additions may be counted as draws. Every reachable color eventually has positive mass almost surely: take a path from an initial fragment; each positive-rate predecessor fragment rings infinitely often and has positive probability of producing the next type at each ring.

For one class \(C\), write \(b_C(t)=e^{\lambda_C t}(1+t)^{d_C}\). By (5) and induction over the class graph,
\[
\mathbb E\|X_C(t)\|_1\le c_C b_C(t).
\tag{6}
\]
Indeed \(e^{vB_C}=e^{\gamma_C v}Q_C+R_C(v)\), where \(Q_C\) is its positive rank-one Perron projection (the identity for a singleton), and \(\|R_C(v)\|\le c e^{(\gamma_C-\varepsilon_C)v}\); the latter is zero if there is no complementary eigenspace. Integrate the already bounded predecessor means against \(e^{(t-s)B_C}\). If the predecessor's exponent exceeds \(\gamma_C\), the kernel is exponentially integrable in \(t-s\); if it equals \(\gamma_C\), integration gives one additional power of \(1+t\); if it is smaller, the integral costs only \(O(e^{\gamma_C t})\). These are exactly (1).

For \(b=b_C\) nonconstant, the expected rate of rings whose mark has a nonzero \(C\)-coordinate is \(O(b'(t))\). For \(\lambda_C>0\), this is (6) for the class and its direct predecessors and \(b'\ge\lambda_C b\). For \(\lambda_C=0\), its class is a singleton with no internal additions, all predecessor degrees are at most \(d_C-1\), and \(b'=d_C(1+t)^{d_C-1}\). With a constant \(b\) and \(\lambda_C=0\), no such rings exist, and the coordinate is identically its positive initial mass.

Set \(L_C(t)=\int_0^t b(s)^{-1}\,dM_C(s)\). This martingale converges almost surely and in \(L^1\). Here is the truncation at the only moment endpoint needed. For each finite list of potentially contributing types \(i\), put \(J=\|\xi_i|_C\|_1\) and split at \(J=b(s)\). By compensation, substituting \(u=b(s)\), the expected bracket of the small-jump term is bounded by a constant times
\[
\int_1^\infty\frac{\mathbb E[J^2;\,J\le u]}{u^2}\,du
=\mathbb E\!\left[\frac{J^2}{\max(1,J)}\right]<\infty;
\]
the expected total variation of the large-jump term and its compensator together is bounded by twice a constant times
\[
\int_1^\infty\frac{\mathbb E[J;\,J>u]}{u}\,du=\mathbb E[J\log_+J]<\infty.
\tag{7}
\]
The underlying clocks and mark laws supply these compensators even though their rates are random. The small part converges in \(L^2\) and a.s.; the large part has integrable total variation. The resulting \(L_C(\infty)\) has mean zero.

## 3. Blockwise strong limits and strict positivity

Write \(F_C(s)=\sum_{D\to C}X_D(s)B_{DC}\). The exact variation-of-constants equation is
\[
X_C(t)=x_Ce^{tB_C}+\int_0^t F_C(s)e^{(t-s)B_C}\,ds
+\int_0^t dM_C(s)e^{(t-s)B_C}.
\tag{8}
\]
The last term divided by \(b(t)\) is \(\int_0^t dL_C(s)K_t(s)\), with \(K_t(s)=b(s)e^{(t-s)B_C}/b(t)\). If \(\lambda_C>\gamma_C\), then \(\|K_t(s)\|+\|\partial_s K_t(s)\|\le c e^{-c'(t-s)}\). If \(\lambda_C=\gamma_C\), this estimate holds for \(K_t(s)(I-Q_C)\); its Perron part is
\[
K_t(s)Q_C = \left(\frac{1+s}{1+t}\right)^{d_C}Q_C .
\]
All parts having bounded variation uniformly in \(t\) and vanishing at each fixed \(s\) have zero limiting noise: integrate by parts against \(L_C(s)-L_C(\infty)\) and split the derivative integral at a fixed large \(s\). On the fixed initial segment the integral of the derivative norm tends to zero (directly by the displayed exponential or power bounds); on the tail, \(\sup_{s\ge S}\|L_C(s)-L_C(\infty)\|\to0\) a.s. For \(L^1\) the corresponding uniform bound on the expected norm tending to zero suffices, by Tonelli. The only surviving part is \(\lambda_C=\gamma_C,\ d_C=0,\ \lambda_C>0\), when the noise limit is \(L_C(\infty)Q_C\).

We now proceed in topological order, writing \(W_C=(W_i)_{i\in C}\).
- If \(\lambda_C>\gamma_C\), exactly the direct predecessors with \((\lambda_D,d_D)=(\lambda_C,d_C)\) contribute to \(f=\lim F_C(s)/b_C(s)\), each with positive coordinates in \(W_D\). Thus \(f\ge0\) is nonzero. In (8) change variables to \(t-s\), and dominate the tail by the exponentially integrable kernel. The limit is \(W_C=f(\lambda_C I-B_C)^{-1}\), strictly positive in every coordinate by the irreducible block resolvent (or scalar).
- If \(\lambda_C=\gamma_C,\ d_C\ge1\), the predecessors with \((\lambda_D,d_D)=(\lambda_C,d_C-1)\) give \(f=\lim F_C(s)/(e^{\lambda_C s}(1+s)^{d_C-1})\ge0\), nonzero. Only the Perron part of the kernel yields the extra power. The limit is \(W_C=fQ_C/d_C\), strictly positive in every coordinate.
- If \(\lambda_C=\gamma_C>0,\ d_C=0\), all predecessors have strictly smaller exponential rates. The limit is
\[
W_C=\left(x_C+\int_0^\infty e^{-\lambda_C s}F_C(s)\,ds+L_C(\infty)\right)Q_C.
\tag{9}
\]
The integral exists a.s. and in \(L^1\) by (6). The vector is nonnegative and lies on a single left Perron ray. Strict positivity is proved below.
- If both parameters are zero, the class is a singleton with no incoming additions and has its constant positive initial mass.

The assertions in the first two bullets hold both a.s. and in \(L^1\). For the exponential kernel, on each bounded backward time window the already proved normalized feeder convergence and boundedness give convergence under integration, and (6) bounds the expected discarded tail. For the Perron power kernel, use the corresponding weighted Cesàro convergence (the rescaled kernel has mass tending to \(1/d_C\) and vanishing mass on every fixed initial interval). The exponentially damped complementary kernel in the second and third bullets vanishes by the lower polynomial degree or by the strictly lower exponential rate of the feeder, respectively. The same estimates and pathwise normalized boundedness prove the almost-sure versions. They also show every zero-rate coefficient is deterministic.

For strict positivity in (9), first run the pure class starting from one positive fragment \(me_i\) in that class and discard all children outside it. With no feeder, its nonnegative Perron coefficient has mean \(me_iQ_C\ne0\), by (7) and (9). Hence the limit is positive with positive probability from any such fragment. In fact it is positive almost surely once one fragment is present. Every row of \(B_C\) has positive sum, so the chosen immortal fragment has infinitely many rings producing some fixed type \(j\in C\) of mass at least a fixed \(\eta>0\). At each such ring split off mass \(\eta\) of type \(j\). The independent pure-class descendant trees of these fragments each have a fixed positive probability of a positive limit. Almost surely one succeeds; its age differs from \(t\) by its finite birth time, so it gives a strictly positive lower bound for the total normalized limit. This argument, starting at the first appearance of any fragment of \(C\), applies with external feeders too. It proves (2).

## 4. Inversion of the draw clock

Let \(T_n\) be the \(n\)-th ring of all fragments, including rings with zero additions. Its post-ring state has exactly the discrete urn law. Conditional on the state at \(T_{n-1}\), the product of the holding time \(T_n-T_{n-1}\) with the current total activity is unit exponential, independent of the next ring type and mark. Therefore the integrated activity at \(T_n\) is a sum of iid unit exponentials and is asymptotic to \(n\) a.s. By (2),
\[
\sum_i a_iX_i(t)\sim A_*e^{\lambda t}t^d.
\]
For \(\lambda>0\) this gives \(n\sim (A_*/\lambda)e^{\lambda T_n}T_n^d\) and \(T_n\sim(\log n)/\lambda\). Substitute into (2) to obtain (3). For \(\lambda=0\) it gives \(T_n\sim((d+1)n/A_*)^{1/(d+1)}\), giving (4). No uniform integrability at this random clock is being asserted.