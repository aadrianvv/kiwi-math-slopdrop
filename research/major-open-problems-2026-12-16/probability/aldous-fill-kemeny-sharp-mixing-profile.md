# The sharp mixing profile at a fixed Kemeny time

**Research manuscript. The primary hypotheses, sharpness construction and integer certificate have been independently checked within the project.** [Aldous–Fill, Chapter 4 (1994), Open Problem 4.48](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S7.html) asks whether the variation threshold \(\tau_1\) is at most the Kemeny time \(\tau_0\), and whether the relaxation time \(\tau_2\) is at most the optimal stationary stopping time parameter \(\tau_1^{(2)}\). The first answer is **no**, already on three states. We give the exact worst-case mixing profile for every finite state count and every threshold, and in particular the sharp unrestricted factor \(1.08799817\ldots\) instead of \(1\). The second answer is **yes**, by an elementary eigenfunction test.

The upper bound combines two published theorems: [Jerison (2013), Theorem 1.4](https://arxiv.org/pdf/1310.8021#page=3) on strong stationary times from the reversible spectrum, and [Abbe–Huang–Telatar (2013), abstract weighted-exponential formulation, Conjecture 2 as proved in §2](https://arxiv.org/pdf/1103.5478#page=1) ([journal DOI](https://doi.org/10.1109/TIT.2013.2240762)). Jerison's Examples 2.1–2.3 already use nearly one-way and sticky-endpoint walks to show sharpness in other normalizations. We use independently adjustable downhill rates to obtain exact sharpness at fixed Kemeny time and each state count, rather than claim either imported theorem or the one-way device as new. A targeted search did not locate the exact Kemeny-normalized profile or its application to Open Problem 4.48(a).

## 1. Exact dimension-dependent worst-case profile

Let \(Q\) be an irreducible reversible continuous-time generator on \(n\ge2\) states, with stationary law \(\pi\) and nonzero eigenvalues \(\lambda_1,\ldots,\lambda_{n-1}>0\) of \(-Q\). Put
\[
 \tau_0=\sum_{j=1}^{n-1}\lambda_j^{-1},\qquad
 \bar d_Q(u)=\max_{x,y}\|(e^{uQ})(x,\cdot)-(e^{uQ})(y,\cdot)\|_{\rm TV}.
\]
The formula for \(\tau_0\) is the classical eigentime identity, with the convention of zero time to hit the current state. Let \(G_k\) have gamma law with shape \(k\) and rate \(k\), so its mean is one. Then for every \(t>0\),
\[
 \boxed{\quad\sup_Q\bar d_Q(t\tau_0)
 =\max_{1\le k\le n-1}\Pr(G_k>t).\quad} \tag{1}
\]
The same supremum holds if one instead maximizes distance to stationarity in total variation or uses separation from stationarity. The supremum is over all such generators on exactly \(n\) states. It is approached by reversible birth–death chains on a path.

For the upper bound, take \(P_h=I+hQ\) for \(h>0\) small enough that all its entries and eigenvalues are nonnegative. Jerison's Theorem 1.4 bounds the separation at step \(\lfloor u/h\rfloor\) by the tail of the sum of independent geometric variables with success probabilities \(h\lambda_j\), supported on \(\{1,2,\ldots\}\). Since \(P_h^{\lfloor u/h\rfloor}\to e^{uQ}\) and \(h\,{\rm Geom}(h\lambda_j)\Rightarrow{\rm Exp}(\lambda_j)\), this gives
\[
 s_Q(u)\le\Pr\!\left(\sum_{j=1}^{n-1}\lambda_j^{-1}E_j>u\right),
 \qquad E_j\stackrel{\rm iid}{\sim}{\rm Exp}(1).
 \tag{2}
\]
Continuity of this sum's distribution at \(u>0\) justifies the moving discrete threshold. Here \(s_Q\) is worst separation. The rowwise minorization \((e^{uQ})(x,\cdot)\ge(1-s_Q(u))\pi\) gives \(\bar d_Q(u)\le s_Q(u)\), and worst total variation to \(\pi\) is at most \(\bar d_Q(u)\) by averaging the comparison row against \(\pi\). Put \(u=t\tau_0\); then the weights on the right of (2) are normalized to sum to one. The theorem of Abbe–Huang–Telatar states that the maximal tail of this weighted exponential sum is attained by a vector with \(k\) equal nonzero entries and all others zero, for some \(k\). This is exactly the right side of (1).

For sharpness, fix positive weights \(w_1,\ldots,w_{n-1}\) summing to one; weights with zeros are limits of such weights. On \(\{0,\ldots,n-1\}\) take rate \(w_i^{-1}\) from \(i\) to \(i-1\) and rate \(\varepsilon w_i^{-1}\) in the reverse direction. This gives a reversible irreducible chain with masses proportional to \(\varepsilon^i\). At \(\varepsilon=0\) the generator tends to a pure-death generator, with spectrum consisting of zero and the downhill rates with negative sign. Eigenvalues of finite matrices vary continuously as multisets, so \(\tau_0\to\sum_i w_i=1\); the positive limiting rates keep the reciprocals bounded. By continuity of the finite matrix exponential, at \(t\tau_0\) the probability of not being at \(0\), starting from the last vertex, tends to \(\Pr(\sum_i w_iE_i>t)\), while the stationary probability of not being at \(0\) tends to zero. Thus even the worst total variation to stationarity approaches that weighted tail. Approximate a maximizing equal-subset weight vector by positive weights, using continuity of its exponential convolution, and then take \(\varepsilon\) small. This proves (1) and both companion envelopes.

In fact (2) is sharp as a supremum at every prescribed **simple** positive spectrum: start with distinct downhill rates \(\lambda_i\), let them vary in a neighborhood, and take the positive eigenvalues of the negated perturbed generator listed near their distinct original values. This is a real analytic map of the rates and \(\varepsilon\) near zero, by the simple-root implicit function theorem for the characteristic polynomial. At \(\varepsilon=0\) its rate Jacobian is the identity. A second implicit function theorem therefore adjusts the downhill rates continuously for small positive \(\varepsilon\) to keep the spectrum exactly fixed. The same limit proves sharpness. No such fixed-spectrum assertion is made for repeated eigenvalues.

## 2. Sharp threshold factors, including the original \(e^{-1}\) threshold

Define \(\tau_1(\alpha)=\inf\{u:\bar d_Q(u)\le\alpha\}\) for \(0<\alpha<1\). If \(q_k(\alpha)\) is the unique positive solution of \(\Pr(G_k>q_k(\alpha))=\alpha\), then
\[
 \sup_Q\frac{\tau_1(\alpha)}{\tau_0}=\max_{1\le k\le n-1}q_k(\alpha).
 \tag{3}
\]
The upper follows by evaluating (1) at the displayed maximum. At every smaller \(t>0\) the right side of (1) exceeds \(\alpha\), so there is a chain with \(\bar d_Q(t\tau_0)>\alpha\), and monotonicity and continuity of \(\bar d_Q\) give the lower. The same argument applies to the other two distances. At \(\alpha=e^{-1}\), \(\Pr(G_2>1)=3e^{-2}>e^{-1}\), proving the negative three-state answer to the original question.

For all \(n\ge5\) the maximizing \(k\) at \(\alpha=e^{-1}\) is \(4\). The sharp factor independent of state count is the unique positive root \(q\) of
\[
 e^{-4q}\big(1+4q+(4q)^2/2+(4q)^3/6\big)=e^{-1}.
\]
Here is an exact numerical certificate for the maximizing index, using the rational test point \(x_0=10879/10000\). For \(k\ge282\), the usual exponential-moment bound gives \(\Pr(G_k>x_0)\le e^{-k(x_0-1-\log x_0)}<e^{-1}\), since with \(\delta=x_0-1\) we have \(\delta-\log(1+\delta)=\int_0^\delta u/(1+u)\,du\ge\delta^2/(2(1+\delta))\) and \(282\delta^2>2(1+\delta)\). For \(k<282\) compare \(\sum_{j=0}^{k-1}(kx_0)^j/j!\) to \(e^{kx_0-1}\). Positive Taylor terms give a lower bound of order 900 for the right side; for \(k=4\) use an upper bound of order 24 plus a geometric remainder. The following integer-only certificate is reproducible without special-function libraries:

~~~python
b, x_num = 10000, 10879

def taylor(a, n):
    # Return numerator, denominator, and final power for the nth Taylor sum at a/b.
    num = den = power = 1
    for j in range(1, n + 1):
        power *= a
        num = b*j*num + power
        den *= b*j
    return num, den, power

assert 282*(x_num-b)**2 > 2*b*x_num
for k in range(1, 282):
    a = k*x_num
    left, lden, _ = taylor(a, k-1)
    if k != 4:
        right, rden, _ = taylor(a-b, 900)
        assert left*rden < right*lden
    else:
        m = 24
        c = a-b
        right, rden, power = taylor(c, m)
        rem_den = b*(m+1)*(b*(m+2)-c)
        rem_num = power*c*b*(m+2)
        assert rem_den > 0
        assert left*rden*rem_den > lden*(right*rem_den + rem_num)
~~~

Here the remainder estimate multiplies the first omitted Taylor term by \(1/(1-(kx_0-1)/(24+2))\). Thus \(q_4(e^{-1})>x_0\), while every \(k\ne4\) has its quantile below \(x_0\). The value \(q_4(e^{-1})\) is approximately \(1.08799817\). Equation (3), not the numerical certificate, specifies the whole dimension-and-threshold dependence.

## 3. The second original question

Let \(f\) be a real \(\lambda_1\)-eigenfunction of \(-Q\) with zero stationary mean, where now \(\lambda_1=\min_j\lambda_j=1/\tau_2\). Start at a state \(x\) maximizing \(f(x)>0\). If \(T\) is any randomized stopping time with \(X_T\sim\pi\) and finite expectation, Dynkin's identity gives
\[
 f(x)=\lambda_1\,\mathbb E_x\int_0^T f(X_u)\,du
 \le\lambda_1 f(x)\mathbb E_x T.
\]
Apply the identity first to \(T\wedge n\) and use boundedness of \(f\) and integrability of \(T\). The minimum over \(T\), followed by the worst starting state, proves \(\tau_2\le\tau_1^{(2)}\). A two-state chain has equality: use the first ring of a rate-\(\lambda_1\) refresh to an independent sample from \(\pi\), including a ring whose sample equals the present state. This is the original convention allowing randomized stopping, and that refresh clock may be generated by the actual jump clock plus independent virtual self-rings.