# Shepp's exponent at a high barrier: exact second exponential term and a Gaussian MA(1) discrepancy

Let \(S_t=B_{t+1}-B_t\), \(F_T(h)=\Pr(\sup_{0\le t\le T}S_t\le h)\), and \(\Lambda_S(h)=-\lim_{T\to\infty}T^{-1}\log F_T(h)\). Write \(g=\varphi(h)=(2\pi)^{-1/2}e^{-h^2/2}\), \(u=\overline\Phi(h)\), and \(a=hg\).

**Theorem.** As \(h\to+\infty\),
\[
\Lambda_S(h)=a+a^2+o(a^2).
\tag{1}
\]
For every unit-variance stationary Gaussian MA(1) \(Y_j\), with barrier \(b_h=\Phi^{-1}(F_1(h))\) chosen to match exactly the one-block probability, the logarithmic rate obeys
\[
-\lim_{n\to\infty}\frac1n\log\Pr(Y_j\le b_h,\ 1\le j\le n)
-\Lambda_S(h)=2\overline\Phi(h)(1+o(1)).
\tag{2}
\]
The assertion in (2) is uniform over the MA(1) parameter, which may depend on \(h\). In particular, the proposed Slepian-to-Gaussian-MA(1) representation fails at the **exponent** level for every sufficiently high barrier, even with a newly fitted parameter at each barrier. This does not compare the two exponents at the median barrier.

## 1. The established one-dependent renewal calculation

For strongly one-dependent stationary events \(A_i\), write \(p_j=\Pr(A_1\cap\cdots\cap A_j)\), \(p=p_1\), \(q=p_2\), and \(G_n=\Pr(\bigcap_{i=1}^n A_i^c)\), with \(G_{-1}=G_0=1\). Independence of odd-numbered events gives \(p_j\le p^{\lceil j/2\rceil}\). The general recurrence and reciprocal power series are due to Haiman (1981), as stated in [Haiman (1999), (1.2), (2.13)–(2.15)](https://doi.org/10.1016/S0304-4149(98)00088-X). The root expansion with explicit error appears in the same paper, Theorems 1–2, (1.4). A short derivation in our normalization is as follows.

In inclusion–exclusion the contribution of terms selecting \(n\) splits by the length \(j\) of their terminal consecutive run. That run starts at \(n-j+1\), leaves \(n-j\) unselected when it exists, and is independent of the selected events up to \(n-j-1\). Thus
\[
G_n-G_{n-1}=\sum_{j=1}^n(-1)^j p_jG_{n-j-1}.
\]
With \(Q(z)=\sum_{j\ge1}(-1)^j p_j z^j\), summation gives
\[
\sum_{n\ge0}G_n z^n=\frac{1+Q(z)}{1-z(1+Q(z))}.
\tag{3}
\]
On \(|z|\le3/2\), \(Q(z)=O(p)\) and its derivative is \(O(p)\), uniformly as \(p\downarrow0\). By Rouché there is precisely one zero \(z_0=1+O(p)\) of the denominator inside that disk for small \(p\). The zero is positive real and simple by uniqueness, conjugation and localization; it is an actual pole because \(1+Q(z_0)=1/z_0\). Subtracting its simple-pole part leaves an analytic function in the disk. Consequently \(G_n=C_p z_0^{-n}+O_p((4/3)^{-n})\) with \(C_p\ne0\) (indeed \(C_p>0\) by nonnegativity). The rate is \(\log z_0\). In general \(p_3,p_4\le p^2\), so substituting \(z_0=1+O(p)\) in the denominator gives
\[
\log z_0=p-q+O(p^2).
\tag{4}
\]
If \(q=o(p)\) and \(p_3=o(p^2)\), then also \(p_4\le p_3=o(p^2)\), and the entire tail \(j\ge5\) is \(O(p^3)\). The root equation is then \(1=z_0-pz_0^2+qz_0^3+o(p^2)\); writing \(z_0=1+s\) gives \(s=p-q+2p^2+o(p^2)\). Hence
\[
\log z_0=p-q+\tfrac32p^2+o(p^2).
\tag{5}
\]
For Slepian blocks \(A_i=\{\max_{i-1\le t\le i}S_t>h\}\), the needed sigma-field independence is immediate from independence of Brownian increments on the defining intervals \([i-1,i+1]\), allowing endpoints to touch. A supremum on any fixed time window has no atoms: on a containing segment \([0,T+1]\), separate the independent Brownian bridge and terminal value; every \(B_{t+1}-B_t\) has the same independent normal summand \(B_{T+1}/(T+1)\). Thus \(G_n=F_n(h)\); monotonicity in \(T\) sandwiches noninteger times and gives the same rate.

## 2. Exact one- and two-block asymptotics

[Noonan–Zhigljavsky (2019), (2.7)–(2.8)](https://arxiv.org/pdf/1812.11101#page=3) give the following from Shepp's determinant (an earlier exact formula is Haiman (1999), Proposition 1). Write \(\Phi=\Phi(h)\). The one-block formula is
\[
F_1=\Phi^2-g[h\Phi+g]=1-a-2u+O(g^2),
\tag{6}
\]
since \(u=O(g/h)\). The two-block formula is
\[
F_2=\Phi^3+g^2\Phi+
\tfrac12g^2[(h^2-1)\Phi+hg]+I-2g\Phi[h\Phi+g]-J
\]
where
\[
I=\int_0^\infty\Phi(h-y)^2\varphi(h+y)\,dy,\qquad
J=2^{-1/2}\varphi(\sqrt 2h)\int_0^\infty\Phi(h-y)(\Phi(\sqrt2y)-1/2)\,dy.
\]
Here \(0\le u-I\le 2\int_0^\infty\overline\Phi(h-y)\varphi(h+y)\,dy
\le 2\overline\Phi(\sqrt2h)=O(g^2/h)\): after \(x=h+y\), extending to all \(x\) gives the independent-normal sum tail. Also \(J=O(hg^2)\), using \(\int_0^\infty\Phi(h-y)\,dy=h\Phi+g\) and \(\varphi(\sqrt2 h)=\sqrt{2\pi}g^2\). Thus
\[
F_2=1-2a-2u+\tfrac12a^2+O(hg^2).
\tag{7}
\]
It follows that \(p=1-F_1\sim a\), \(q=1-2F_1+F_2\sim2u=o(p)\), and
\[
p-q=F_1-F_2=a-\tfrac12a^2+o(a^2).
\tag{8}
\]
In particular the algebraic-order Gaussian tail \(2u\) cancels exactly before the exponentially smaller term in (8).

## 3. The small triple overlap

We prove \(p_3=o(p^2)\), the point not supplied by the crude one-dependence bound. Fix \(0<\delta<1/4\). Denote consecutive unit intervals \([0,1],[1,2],[2,3]\) by the outer and middle blocks. An exceedance in either trimmed strip \([1-\delta,1]\) or \([2,2+\delta]\) and in the opposite full outer block costs at most \((2\delta+o(1))p^2\) in total. The opposite blocks are independent, and the known fixed-window Pickands asymptotic for the triangular covariance is \(\Pr(\sup_{[0,\delta]}S_t>h)\sim\delta hg\), e.g. [Noonan–Zhigljavsky, (2.3) and the following specialization](https://arxiv.org/pdf/1812.11101#page=3).

It remains to consider exceedances at \(s\in[0,1-\delta]\), \(t\in[1,2]\), \(v\in[2+\delta,3]\). Here \(r(s,v)=0\), where \(r(x,y)=(1-|x-y|)_+\). Also \(r(s,t)+r(t,v)\le1-\delta\): if both gaps are at most \(1\) the sum is \(2-(v-s)\le1-2\delta\), and otherwise the potentially nonzero term is at most \(1-\delta\). The centered continuous Gaussian field \(S_s+\delta S_t+S_v\) has variance uniformly at most
\[
V_\delta=2+\delta^2+2\delta(1-\delta)=2+2\delta-\delta^2.
\]
Its supremum has finite mean, bounded by a multiple of the Brownian sup norm on \([0,4]\). The triple exceedance on this compact parameter box forces that supremum to exceed \((2+\delta)h\). Borell–TIS bounds its probability by \(\exp(-((2+\delta)h-O_\delta(1))^2/(2V_\delta))\), hence \(o(p^2)\) since \((2+\delta)^2-2V_\delta=3\delta^2>0\). Thus \(\limsup p_3/p^2\le2\delta\); let \(\delta\downarrow0\). Substituting (8) in (5) proves (1).

## 4. Marginally matched Gaussian MA(1)

The innovations representation gives a lag-one correlation \(r=\rho/(1+\rho^2)\), \(|r|\le1/2\), after rescaling to unit variance; the process is strongly one-dependent. The exceedance probability of one site above \(b_h\) is precisely \(p\). By Mills' ratio \(b_h/h\to1\). The adjacent exceedance probability is bounded by the chance that the sum exceeds \(2b_h\), hence by \(\exp(-b_h^2/(1+r))\le \exp(-2b_h^2/3)=o(u)\), uniformly over \(r\). As \(p^2=o(u)\), (4) shows that the MA(1) logarithmic rate is \(p+o(u)=a+2u+o(u)\), whereas (1) is \(a+o(u)\). This proves (2).

## 5. Exact antecedents and scope

* [Haiman (1987), Theorem 2, p. 430, proof pp. 443–445](https://www.numdam.org/article/AIHPB_1987__23_3_425_0.pdf#page=7) already proves the high-barrier leading \(h\varphi(h)\) rate for exactly these Wiener increments, with uniform geometric approximation. [Haiman (1999), Theorem 7, Remark 6, (3.20)–(3.24)](https://doi.org/10.1016/S0304-4149(98)00088-X) uses the same one-dependent block decomposition and supplies the second-order-sized \(O(h^2\varphi(h)^2)\) error for the persistence base, without identifying the coefficient at that order. The general recurrence and root calculation are prior; the new input here is the small triple overlap, which gives the exact coefficient. The 1999 primary article is also accessible as [a copy of the printed paper](https://www.academia.edu/111508689/First_passage_time_for_some_stationary_processes).
* The arXiv author version of [Noonan–Zhigljavsky, §2.6, near (2.14)–(2.15)](https://arxiv.org/pdf/1812.11101#page=7) suggests a possible term on the \(\varphi(h)\) scale after the leading \(h\varphi(h)\). Its intermediary expansion of \(2h\varphi(h)\Phi(h)^2\) loses a factor \(\varphi(h)\): the actual expansion is \(2h\varphi(h)-4\varphi(h)^2(1+O(h^{-2}))\). This is consistent with their exact (2.8), and the older Haiman error estimate already excludes such a term in the exact rate. No claim is made about the final journal typesetting.
* [Aurzada–Bothe–Druet–Kettner–Profeta (2025), Prop. 3.1 and proof, pp. 263–265](https://www.impan.pl/shop/en/publication/transaction/download/product/115926#page=7) use precisely \(b_h\) in the unit-variance normalization (their unnormalized threshold multiplies it by \(\sqrt{1+\rho^2}\)). Their proof passes from Gaussian marginals of a probability-integral transform to a jointly Gaussian vector without justification. The discrepancy (2) directly excludes the resulting exponent equality for every large barrier, separately from the finite-block median counterexample. It does not contradict the paper's independent perturbation theorem for genuine Gaussian MA(1) processes.
