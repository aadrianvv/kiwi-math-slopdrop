# The sharp second-order Gaussian tail envelope for Rademacher sums

Let \(\varepsilon_i\) be independent fair signs, let \(\bar\Phi(x)=\mathbb P(Z\ge x)\) for a standard Gaussian \(Z\), and take the supremum over all finite real arrays with \(\sum_i a_i^2=1\). Then
\[
 \sup_{\boldsymbol a}\frac{\mathbb P(\sum_i a_i\varepsilon_i\ge x)}{\bar\Phi(x)}
       =1+\frac{3+o(1)}{x^2}\qquad(x\to\infty). \tag{1}
\]
The same asymptotic holds for the strict tail. Both suprema have the same expansion even if restricted to arrays of equal nonzero magnitudes. Moreover, for any family giving the coefficient \(3\) in (1), write \(B=(\sum_i a_i^4)^{1/2}\). Then \(x^3 B\to6\), and for every \(\eta>0\),
\[
    \sum_{\left|\,|a_i|/B-1\,\right|>\eta} a_i^2\longrightarrow0. \tag{2}
\]
Thus near-sharp large-threshold tails concentrate their variance on asymptotically equal coefficients. This is a second-order, asymptotic result; it does not assert exact equal-weight optimality at any sufficiently large finite threshold. Edelman's conjecture as stated in [Pinelis, (1.6)](https://arxiv.org/pdf/1007.2137#page=3) was already disproved at finite thresholds by [Pinelis, 2015](https://arxiv.org/abs/1204.1761), who also credits Zhubr for a separate example.

## 1. Localizing any array whose tail exceeds the Gaussian

The fixed tilt at the threshold and bounded-variation Berry–Esseen comparison below also appear in [Pinelis, §2](https://arxiv.org/pdf/1007.2137). We use them first to restrict the arrays, then replace the one-sided comparison by a band-limited majorant.

We may assume \(a_i\ge0\). Put \(S=\sum_i a_i\varepsilon_i\), \(u_i=x a_i\), \(F(u)=u^2/2-\log\cosh u\), and \(D=\sum_i F(u_i)\ge0\). Under exponential tilt at \(x\), denoted by \(\mathbb P_x\), the signs remain independent with means \(\tanh u_i\). Write \(\mu=\sum_i a_i\tanh u_i\le x\) and \(\sigma^2=\sum_i a_i^2\operatorname{sech}^2 u_i\le1\). With \(J_x(t)=e^{-x t}\mathbf1_{\{t\ge0\}}\),
\[
 \mathbb P(S\ge x)=e^{-x^2/2-D}\,\mathbb E_x[J_x(S-x)] . \tag{3}
\]
The functions \(u^2\tanh^2 u/F(u)\) and \(u^4\operatorname{sech}^4 u/F(u)\) are bounded for \(u>0\): \(F(u)\sim u^4/12\) at zero, is positive for \(u>0\), and \(F(u)\sim u^2/2\) at infinity. Hence
\[
  1-\sigma^2\le C D/x^2,\qquad
  \sum_i\mathbb E_x|a_i\varepsilon_i-a_i\tanh u_i|^3
       \le2\sum_i a_i^3\operatorname{sech}^2u_i\le C\sqrt D/x^2. \tag{4}
\]
The first third-moment bound uses that each absolute centered summand is at most \(2a_i\); the second follows from Cauchy–Schwarz with \(\sum_i a_i^2=1\).

If \(D\ge c x^2\) for a fixed sufficiently small \(c>0\), (3) with the expectation bounded by one is strictly below \(\bar\Phi(x)\) for all large \(x\). Otherwise \(\sigma^2\ge1/2\) by (4). The Berry–Esseen theorem, integrated against the bounded-variation function \(J_x\) of total variation two, compares the expectation in (3) to its value for a Gaussian of mean \(\mu\), variance \(\sigma^2\), with additive error \(O(\sqrt D/x^2)\), uniformly. This includes the value at zero in \(J_x\), using the same uniform bound for left limits of distribution functions. Let \(\varphi\) denote the standard Gaussian density and put
\[
 I_0(x)=\int_0^\infty e^{-xs}\varphi(s)\,ds
       =e^{x^2/2}\bar\Phi(x)
       =\frac{1+O(x^{-2})}{\sqrt{2\pi}\,x}.
\]
Since \(\mu\le x\), \(\sigma\le1\), the tilted Gaussian value is at most \(\sigma^{-1}I_0(x)\): its density at \(x+s\) is at most \(\varphi(s)/\sigma\) for \(s\ge0\). Dividing (3) by \(\bar\Phi(x)\) therefore bounds the ratio by
\[
       e^{-D}\left(1+C D/x^2+C\sqrt D/x\right).
\]
Its logarithm is nonpositive unless \(D\le C_1/x^2\) for a fixed constant \(C_1\), using \(x\) sufficiently large. Thus only that regime can contribute to the supremum above one. Uniformly in this regime,
\[
 \max_i u_i=O(x^{-1/2}),\qquad B=O(x^{-3}),\qquad
 1-\sigma^2=O(x^{-4}),\qquad
   D=\frac{x^4 B^2}{12}+o(x^{-2}). \tag{5}
\]
Indeed each \(F(u_i)\le D\) first forces \(\max u_i\to0\), then the Taylor expansion bounds the maximum and the sum of fourth powers. The summed Taylor remainder is \(O((\max u_i^2)x^4 B^2)\).

## 2. A band-limited comparison with a sharp one-sided error

Fix \(0<\epsilon<1/2\). Use the angular Fourier convention \(\widehat f(t)=\int_{\mathbb R}f(s)e^{-its}\,ds\), with inverse \((2\pi)^{-1}\int \widehat f(t)e^{its}\,dt\). Put \(T=(1-\epsilon)\pi/B\). The centered tilted characteristic function \(\chi(t)=\mathbb E_x[e^{it(S-\mu)}]\) satisfies
\[
     |\chi(t)|\le e^{-c_\epsilon t^2}\quad (|t|\le T). \tag{6}
\]
To see it, the squared absolute characteristic function of the \(i\)-th summand is \(1-\operatorname{sech}^2 u_i\sin^2(t a_i)\). Retain just the indices with \(|t|a_i\le(1-\epsilon/2)\pi\). The omitted variance mass is at most
\[
  \frac{t^2 B^2}{(1-\epsilon/2)^2\pi^2}
      \le \left(\frac{1-\epsilon}{1-\epsilon/2}\right)^2<1.
\]
On the retained arc, \(\sin^2(t a_i)\ge c_\epsilon' t^2 a_i^2\). Also \(\operatorname{sech}^2u_i\ge1/2\) by (5). Multiplying the individual bounds proves (6).

On \(|t|\le x^{1/8}\), the centered tilted third moments are \(-2 a_i^3\tanh u_i\,\operatorname{sech}^2u_i\), whose absolute sum is \(O(x B^2)\), and the fourth moments have sum \(O(B^2)\). Taylor-expand each centered characteristic function and then its logarithm; the additional squared-log errors sum to \(O(t^4B^2)\), since \(|t|\max_i a_i=o(1)\). Thus
\[
    \log\chi(t)=-\sigma^2t^2/2+O(xB^2|t|^3+B^2|t|^4)
    \quad (|t|\le x^{1/8}).
\]
The remainder is uniformly \(o(1)\) there, by (5). Integrating the exponential comparison on the small interval, then using (6) on the rest, yields
\[
 \int_{-T}^{T}\left|\chi(t)-e^{-\sigma^2t^2/2}\right|\,dt
          =O(xB^2)+O_\epsilon(e^{-c_\epsilon' x^{1/4}}), \tag{7}
\]
uniformly in the localized regime. The Gaussian comparison includes any common mean shift without changing this integral.

We now use the classical one-sided band-limited majorant of the truncated exponential, due to Graham–Vaaler and given e.g. in [Carneiro–Littmann, Theorem 2(ii), \(c=0\)](https://arxiv.org/pdf/1309.1527#page=3). With \(\Delta=T/(2\pi)\) it gives a nonnegative integrable majorant \(M\ge J_x\), with angular Fourier support \([-T,T]\), and exact excess
\[
  \int (M-J_x)
    =\frac1{\Delta}\left(\frac1{1-e^{-x/\Delta}}-\frac{\Delta}{x}\right)
    =\frac{\pi}{T}+O(x/T^2).
\]
It majorizes also the upper limiting value \(1\) at zero, by continuity from the right. Nonnegativity gives \(\sup|\widehat M|\le\int M=O(1/x+B)\). Fourier inversion and (7) show that its expectation under the tilted law differs from that under the Gaussian of mean \(\mu\), variance \(\sigma^2\), by \(o(x^{-3})\), uniformly (indeed the main error bound is \(O(B^2)\)). The Gaussian expectation of the nonnegative excess \(M-J_x\) is at most its integral times \(1/(\sqrt{2\pi}\sigma)\). Consequently (3), (5) and \(I_0(x)\sim1/(\sqrt{2\pi}x)\) give
\[
   \frac{\mathbb P(S\ge x)}{\bar\Phi(x)}
   \le 1+\frac{xB}{1-\epsilon}-\frac{x^4B^2}{12}
                  +o(x^{-2}). \tag{8}
\]
Writing \(z=x^3 B\), the coefficient on the right is bounded by the maximum of \(z/(1-\epsilon)-z^2/12\), namely \(3/(1-\epsilon)^2\). This is uniform for fixed \(\epsilon\), so send \(x\to\infty\) and then \(\epsilon\downarrow0\). This proves the upper half of (1).

## 3. The lattice lower bound at every threshold

Take \(n_*=x^6/36\) and choose an even integer \(m\) with \(|m-x\sqrt{n_*}|\le1\). Choose \(n\) to be the largest even integer strictly less than \((m/x)^2\), so that the support point \(y=m/\sqrt n\) of the equally weighted law lies strictly above \(x\). For all large \(x\) this is admissible, and
\[
 n\sim x^6/36,\qquad 0<y-x=O(x^{-5}),\qquad h=2/\sqrt n .
\]
Thus it suffices for both tail conventions to use \(\mathbb P(S_n\ge y)\), where \(S_n=(\varepsilon_1+\cdots+\varepsilon_n)/\sqrt n\).

Tilt at \(x\) as before. The mean is \(\mu=\sqrt n\tanh(x/\sqrt n)=x+O(x^{-3})\) and \(\sigma^2=1+O(x^{-4})\). Uniformly on the tilted support \(y+s\) with \(s\in[0,6\log x/x]\), Stirling's formula gives
\[
  \mathbb P_x(S_n=y+s)
      =\frac h\sigma\,\varphi((y+s-\mu)/\sigma)\big(1+O(n^{-1/2})\big)
      =h\,\varphi(s)(1+o(x^{-2})).
\]
For detail, write \(S_n=(2K-n)/\sqrt n\), \(K\) binomial with \(p=(1+\tanh(x/\sqrt n))/2\), and \(q=K/n\) at the support point. Both are bounded away from \(0,1\) and \(q-p=(y+s-\mu)/(2\sqrt n)\). The Stirling density factor \(1/\sqrt{2\pi n q(1-q)}\) can use \(p\) at relative error \(O(n^{-1/2})\). The rate exponent is \(n D_{\mathrm{KL}}(q\|p)=n(q-p)^2/[2p(1-p)]+O(n|q-p|^3)\), with remainder \(O(n^{-1/2})\) since \(|y+s-\mu|\le1\). This proves the first comparison; the shift \(y-\mu=O(x^{-3})\) and variance estimate give the second.

The weighted tilted sum beyond this range is \(O(x^{-6})\), since it is bounded by the supremum of \(e^{-xs}\) there. The same bound suffices for extending the Gaussian lattice sum. Euler's trapezoid rule now gives
\[
 \mathbb E_x[e^{-x(S_n-y)}\mathbf1_{\{S_n\ge y\}}]
   =h\sum_{j\ge0}e^{-x jh}\varphi(jh)+o(x^{-3})
   =I_0(x)+\tfrac h2\varphi(0)+o(x^{-3}).
\]
Indeed the trapezoid remainder is \(O(h^2\int_0^\infty |(e^{-xs}\varphi(s))''|\,ds)=O(h^2x)\). This bound follows on each mesh interval from the second-derivative error of linear interpolation. The relative endpoint gain is \(xh/2=(6+o(1))/x^2\), while the tilt cumulant deficit is \(x^4/(12n)=(3+o(1))/x^2\). The factor for threshold displacement \(e^{-x(y-x)}=1+O(x^{-4})\) is negligible. Multiplying completes the lower half of (1).

## 4. Stability of the coefficient scale and the variance profile

For any family attaining the coefficient \(3\), localization and (5) hold. The variable \(z=x^3 B\) is bounded, and (8) with \(\epsilon\downarrow0\) shows that each subsequential limit \(z_0\) must maximize \(z-z^2/12\), hence \(z_0=6\).

If a positive amount of variance mass were carried along a subsequence by indices with \(a_i\le(1-\eta)B\), those indices alone would give (6) up to \(T=(1+\eta/2)\pi/B\), for \(0<\eta<1\): their arguments stay a fixed distance below \(\pi\), uniformly over the whole range. The rest of the proof then gives the smaller maximal coefficient \(3/(1+\eta/2)^2\), a contradiction. Thus lower relative deviations carry vanishing variance for every \(\eta>0\). With probability weights \(a_i^2\), the nonnegative variable \(Y=a_i^2/B^2\) has expectation one. Lower deviations vanishing imply \(\mathbb E(1-Y)_+\to0\), by bounding it by a small threshold plus its tail probability. Since \(\mathbb E(Y-1)_+=\mathbb E(1-Y)_+\), upper relative deviations carry vanishing mass as well. This is (2).

**Priority and limitations.** [Pinelis, *An asymptotically Gaussian bound on the Rademacher tails*, Theorem 1.1](https://arxiv.org/pdf/1007.2137#page=4) settled Efron's leading-order question with an explicit \(1+O(1/x)\) relative bound. Bentkus–Dzindzalieta determined the best *uniform all-threshold constant multiplier*, a distinct result. The Fourier majorant used here is classical and credited; the new coupling is the variance-based resonance exclusion up to angular bandwidth \(\pi/B\), the sharp coefficient \(3\), and the necessary asymptotic variance profile. Targeted priority searches did not locate this expansion. It does not assert that exact finite-threshold optimizers are equal-weight, nor classify them.
