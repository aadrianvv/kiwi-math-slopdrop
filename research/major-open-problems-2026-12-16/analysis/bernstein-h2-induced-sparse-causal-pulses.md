# Deterministic induced realizations of the \(H_2\) norm and the sharp separable-norm obstruction

For an \(r\times m\) causal matrix impulse response \(H\), with columns \(H_j\), write
\[
 \|H\|_{\mathcal H_2}^2=\int_0^\infty\|H(t)\|_{\rm HS}^2\,dt
                       =\sum_{j=1}^m\|H_j\|_{L^2}^2.
\]
This is the usual \(H_2\) norm of the transfer function of a stable strictly proper finite-dimensional system. We consider the zero-initial-state convolution \(T_Hw=H*w\) on the half-line.

**Theorem.** There exist fixed, infinite-dimensional Hilbert spaces \(\mathcal D,\mathcal E\) of actual deterministic causal signals, chosen independently of \(H\), such that for every \(H\in L^2(\mathbb R_+;\mathbb R^{r\times m})\) and every \(w\in\mathcal D\),
\[
 \boxed{\ \|T_Hw\|_{\mathcal E}=\|H\|_{\mathcal H_2}\,\|w\|_{\mathcal D}\ .\ }
\tag{1}
\]
All inputs are bounded smooth functions; the outputs are smooth functions in the usual local sense. In particular the \(H_2\) norm is induced as an ordinary operator norm for this fixed pair. The input norm is clock-scheduled, not a norm over all time shifts or all signals of a usual Bochner space. No probability or distributional impulses are used.

For comparison, among input/output spaces with **separable** norms of the form
\[
 \|w\|_{\mathcal D_0}=\|\,|w(\cdot)|_{\rm in}\,\|_X,\qquad
 \|z\|_{\mathcal E_0}=\|\,|z(\cdot)|_{\rm out}\,\|_Y,
\tag{2}
\]
where \(X,Y\) are scalar function lattices and \(|\cdot|_{\rm in},|\cdot|_{\rm out}\) are any spatial norms, the optimal uniform two-sided multiplicative distortion to \(H_2\) is
\[
 \boxed{\quad \sqrt{\min(m,r)}.\quad}
\tag{3}
\]
Here distortion means the infimum of \(\beta/\alpha\) over choices of spaces and \(0<\alpha\le\beta<\infty\) for which the induced gain lies in \([\alpha\|H\|_{\mathcal H_2},\beta\|H\|_{\mathcal H_2}]\) for every \(H\). The lower bound already holds for stable rational systems; the upper bound holds for every causal \(L^2\) kernel.

**Original scope and antecedents.** [Bernstein, *Some Open Problems in Matrix Theory Arising in Linear Systems and Control* (1992), §4, p. 417](https://dsbaero.engin.umich.edu/wp-content/uploads/sites/441/2019/06/BernsteinOpenProblems.pdf#page=9) asks: “Do there exist normed spaces \(\mathcal D\) and \(\mathcal E\) such that the \(H_2\) norm is induced?” His spaces are classes of vector-valued exogenous and error signals; no coordinatewise/product or time-translation requirement is imposed in that question. [Chellaboina–Haddad (1995), pp. 2137–2139](https://haddad.gatech.edu/journal/00478340.pdf#page=2) reiterate the function-space question and solve the companion *spatial matrix* question negatively, via a characterization of unitarily invariant mixed-induced matrix norms. [Antoulas, §5.5.1 following (5.28)](https://doi.org/10.1137/1.9780898718713.ch5) discusses the negative MIMO conclusion from the spatial obstruction and the standard one-input/one-output exceptions. The distinction here is between the literal function-space question, which admits nonsplit signal norms, and the negative separable statement, justified directly in §3. The \(L^2\to L^\infty\) Gramian formula is classical and is already identified in Bernstein's discussion of (4.13); our comparison is the optimal distortion over the entire class (2). Focused searches did not find the pulse-space realization or the sharp separable distortion statement.

## 1. A fixed pulse code and recovery from its output

Choose \(0\le p\in C_c^\infty((0,1))\) nonzero. Let the pulse locations be \(t_k=4^k\), \(k\ge1\). Give each pulse a color \(c_k=(i_k,j_k)\) from a fixed enumeration of \(\mathbb N\times\{1,\ldots,m\}\): the \(a\)-th color, \(a\ge1\), is assigned to \(k\) with \(v_2(k)=a-1\). For each color \(c\),
\[
 B_c(K):=\sum_{\substack{k\le K\\c_k=c}}\frac1k\ \longrightarrow\ \infty.
\tag{4}
\]
Indeed for the \(a\)-th color the sum is \(2^{-a}\log K+O_a(1)\). The pulses are cross-color disjoint in time.

For every \(\ell^2\)-array \(h=(h_{ij})_{i\ge1,\,1\le j\le m}\) with \(h_{ij}\in L^2(\mathbb R_+;\mathbb R^r)\), extend each kernel by zero to negative time and form the actual output function
\[
 \mathcal J h(t)=\sum_{k\ge1}(p*h_{i_k j_k})(t-t_k).
\tag{5}
\]
Each sum on a compact time interval is finite; each term is smooth by convolution with \(p\). For any finite \(T\), every \(l\)-th derivative has supremum on \([0,T]\) bounded by a constant depending only on \(T,l,p\) times \(\|h\|_{\ell^2(L^2)}\): each term is at most \(\|p^{(l)}\|_2\|h_{i_kj_k}\|_2\) and at most finitely many \(k\)'s can contribute. We prove that (5) is injective, and give a reconstruction independent of the unknown kernels.

Fix a finite observation length \(T>0\). For every sufficiently large \(k\) and every \(0\le u\le T\), the kth observation window has only its own response and earlier crosstalk:
\[
 \mathcal J h(t_k+u)=(p*h_{i_kj_k})(u)+R_k(u),\qquad
 R_k(u)=\sum_{\ell<k}\int_0^1p(v)h_{i_\ell j_\ell}(t_k+u-t_\ell-v)\,dv.
\tag{6}
\]
All arguments of these past kernels lie in the lag interval
\[
 I_{k,T}=[t_k-t_{k-1}-1,\ t_k+T].
\]
At each fixed \(u\), the lag intervals in the separate integrals in (6) are pairwise disjoint, since the previous pulse locations are spaced by more than one. Define \(e_{k,T}=\sum_{i,j}\int_{I_{k,T}}|h_{ij}(s)|^2\,ds\). Even when the same color occurs many times, disjointness of its lag intervals gives, by Cauchy–Schwarz,
\[
 \sup_{0\le u\le T}|R_k(u)|
 \le \|p\|_2\sqrt{k e_{k,T}}.
\tag{7}
\]
For fixed \(T\), the \(I_{k,T}\)'s are pairwise disjoint for all large \(k\), because \(t_{k+1}-t_k-1>t_k+T\) eventually. Therefore \(\sum_{k\text{ large}}e_{k,T}\le \|h\|_{\ell^2(L^2)}^2\).

For any fixed color \(c=(i,j)\), take harmonic averages of the observed windows:
\[
 \frac{1}{B_c(K)}
   \sum_{\substack{k\le K\\c_k=c}}\frac{\mathcal J h(t_k+u)}k
      \ \longrightarrow\ (p*h_{ij})(u)
\tag{8}
\]
uniformly on \([0,T]\). In fact (7) bounds the norm of the sum of the crosstalk terms by \(\|p\|_2(\sum e_{k,T})^{1/2}B_c(K)^{1/2}\) before division by \(B_c(K)\), and any finitely many initial windows cost only \(O(1/B_c(K))\). This proves convergence in (8) without a tail-decay assumption beyond finite energy of the kernels. From \(p*h_{ij}\) one recovers \(h_{ij}\) by Laplace transforms: \(p\) is nonnegative and nonzero, so its Laplace transform is strictly positive for all positive real parameters. The transforms exist there for \(L^2\) causal kernels by Cauchy–Schwarz, and uniqueness follows, for instance, from analyticity and Fourier uniqueness after exponential damping. Arbitrary finite \(T\) in (8) thus gives injectivity of \(\mathcal J\).

## 2. Exact Hilbert signal norms

The input space consists of the functions
\[
 w_a(t)=\sum_{k\ge1}a_{i_k}\,p(t-t_k)e_{j_k},
       \qquad a=(a_i)\in\ell^2,
 \qquad \|w_a\|_{\mathcal D}=\|a\|_{\ell^2}.
\tag{9}
\]
The coefficients \(a_i\) are uniquely specified by the pulse amplitudes. Disjointness gives \(\|w_a\|_\infty\le\|p\|_\infty\|a\|_{\ell^2}\) (and the same for each derivative with \(p\) replaced by that derivative). The map (9) is a Hilbert-space isometry onto a space of actual functions. Nonzero signals have infinite energy in time, which is permitted by the literal question; they are ordinary functions. For the stronger scaled-isometry statement (1) with all causal square-integrable kernels and at least two input channels, a nonzero finite-energy input cannot replace them: choose two channels, at least one with a nonzero input component, and use that pair of components in reverse order with opposite signs as one row of the kernel. This nonzero square-integrable row annihilates the input by commutativity of scalar convolution. The observation does not rule out an induced norm identity that holds only after a supremum. This admissible input class is not closed under arbitrary time shifts.

The output space is the range \(\mathcal E=\mathcal J(\ell^2(L^2))\), with norm \(\|\mathcal J h\|_{\mathcal E}=\|h\|_{\ell^2(L^2)}\). Section 1 proves this is an actual Hilbert space of functions, not a hidden array of tagged outputs: all its coordinates are uniquely reconstructed from the single observed function by (8). It embeds continuously into \(C^\infty_{\rm loc}\). It is nonstandard as a signal norm, even though causal right shifts act isometrically on it (they correspond to right shifts of the recovered kernels). Completeness is with respect to the displayed norms, not the ambient topology of local uniform convergence.

For the tested kernel \(H\), linearity and local finiteness give \(T_H w_a=\mathcal J h\), with \(h_{ij}=a_i H_j\). Hence
\[
 \|T_H w_a\|_{\mathcal E}^2
   =\sum_{i,j}|a_i|^2\|H_j\|_{L^2}^2
   =\|a\|_{\ell^2}^2\,\|H\|_{\mathcal H_2}^2,
\]
proving (1). The spaces depend only on \(p\), the schedule, and signal dimensions, not on the transfer function. One can instead choose a single schedule on \(\mathbb N^2\) and take both spatial signal spaces to be \(\ell^2\). The same proof then applies to any causal square-integrable Hilbert–Schmidt kernel on \(\ell^2\), and finite-channel systems can be extended by zero in the other channels. Alternatively skip pulses of unused input channels to obtain the assertion on finite-dimensional signal values directly.

## 3. The sharp obstruction for separable norms

We take the full mixed spaces in (2): a measurable vector-valued input or output belongs to the space exactly when its pointwise spatial norm belongs to the corresponding scalar lattice. The scalar lattices have their usual solidity property: domination of absolute values implies domination of norms. Any admissible candidate must make all the tested convolutions defined and bounded. Fix the positive scalar kernel \(b(t)=e^{-t}\), \(t\ge0\), and consider \(H(t)=b(t)M\). Its gain for (2) is exactly
\[
 \|T_{bM}\|_{\mathcal D_0\to\mathcal E_0}
       =\|T_b\|_{X\to Y}\,\|M\|_{{\rm in}\to{\rm out}}.
\tag{10}
\]
The upper bound uses
\(|(bM)*w(t)|_{\rm out}\le \|M\|_{{\rm in}\to{\rm out}}\,(b*|w|_{\rm in})(t)\)
and solidity of \(Y\). The lower bound tests \(w(t)=f(t)v\) with fixed spatial direction \(v\), then takes the two independent suprema. The scalar norm of \(T_b\) is positive and finite for a candidate with finite uniform distortion, already by testing a nonzero rank-one \(M\).

For \(N(M)=\|M\|_{{\rm in}\to{\rm out}}\), let \(B_{\rm in}\) and \(B_{\rm out}^*\) denote the input and output-dual spatial unit balls, and put
\[
 c=\big(\max_{x\in B_{\rm in}}\|x\|_2\big)
   \big(\max_{y\in B_{\rm out}^*}\|y\|_2\big).
\]
From \(N(M)=\max_{x,y}|y^* Mx|\) we have \(N(M)\le c\|M\|_{\rm op}\); the maximum of \(N(M)/\|M\|_{\rm HS}\) is \(c\), achieved at a rank-one Euclidean unit matrix aligned with maximizers in the two balls. On a rank-\(d\) partial isometry \(M_0\), where \(d=\min(m,r)\), we instead have \(N(M_0)/\|M_0\|_{\rm HS}\le c/\sqrt d\). Because \(\|bM\|_{\mathcal H_2}=\|b\|_2\|M\|_{\rm HS}\), (10) gives distortion at least \(\sqrt d\) after any overall rescaling. This strengthens the negative exact conclusion but is consistent with the spatial matrix norm theorem of Chellaboina–Haddad.

For the upper bound, use Euclidean spatial norms. The \(L^1_m\to L^2_r\) gain is
\[
 \sqrt{\lambda_{\max}\!\left(\int_0^\infty H(t)^*H(t)\,dt\right)}.
\]
Minkowski yields the upper bound by integrating translates of \(H(\cdot)v\), and taking an \(L^1\)-normalized sequence approximating a causal impulse in a maximizing spatial direction gives equality by \(L^2\) continuity of translations. Likewise the \(L^2_m\to L^\infty_r\) gain is \(\sqrt{\lambda_{\max}(\int_0^\infty H(t)H(t)^*dt)}\): at each time \(t\), the squared norm of the evaluation map is the top eigenvalue of the same integral truncated at \(t\); take the increasing limit. Evaluation agrees with essential supremum because \(L^2*L^2\) is continuous by \(L^2\) translation continuity. These Gramians have \(\mathcal H_2\) norm squared as their trace and size \(m\) and \(r\) respectively. Choose the smaller one to achieve distortion \(\sqrt d\). This proves (3) and explicitly separates the affirmative deterministic construction from the familiar negative MIMO conclusion in standard separable signal spaces.