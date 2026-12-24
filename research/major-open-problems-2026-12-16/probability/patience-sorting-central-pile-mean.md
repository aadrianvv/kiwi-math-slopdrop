# The mean size of an individual central patience-sorting pile

17 December 2026. Research draft, independently proof-checked.

## 1. Exact claim and prior

Read a uniform random permutation of \(1,\ldots,n\) from left to right. Put each card on the leftmost pile whose top is larger, or open a pile on the right if there is none. Write \(S_n(i)\) for the number of cards in pile \(i\), zero if that pile never opens.

**Theorem.** For \(i=i(n)\) with \(i/\sqrt n\to\alpha\in(0,2)\),
\[
 \mathbb E S_n(i)=\alpha\log(2/\alpha)\sqrt n+o(\sqrt n).
 \tag{1}
\]
Moreover the constants \(c(i)\) in the fixed-pile asymptotic \(\mathbb E S_n(i)=c(i)\log n+O_i(1)\) satisfy \(c(i)\sim i/2\).

Equation (1) is the expectation assertion of [Aldous–Diaconis (1999), Conjecture 11, §5.3, pp. 427–428](https://www.stat.berkeley.edu/users/aldous/Papers/me86.pdf#page=15). Their Proposition 9 gives an exact finite mean identity and their Theorem 12 proves an integrated shape over many piles. Neither allows direct differencing with a controlled remainder at one pile. This manuscript proves the local mean. The [companion](patience-sorting-central-pile-variance.md) disproves the second assertion of Conjecture 11, \(\operatorname{Var} S_n(i)=o(\sqrt n)\), but neither proof resolves the proposed \(L^1\) central-pile law in [their 1993 notes, Conjecture 16](https://www.stat.berkeley.edu/users/aldous/Research/OP/patience.pdf#page=23). A targeted primary-source search located neither the exact local mean nor an older answer to the variance assertion; that is not proof of priority.

## 2. Mean as occupation of a single Plancherel height

In a rate-one Poisson rectangle \([0,1]\times[0,t]\), sort by time and use horizontal coordinates as labels. The number of points \(N_t\) is Poisson of mean \(t\), independently of the sequence of iid continuous labels. A point \((x,s)\) enters pile \(i\) exactly when the longest increasing chain in the strictly southwest rectangle has length \(i-1\): pile assignment is the ending-length dynamic program, equivalently the standard patience-top invariant. By the Poisson insertion formula and the unit-area rescaling of each southwest rectangle, put
\[
 p_i(u)=\mathbb P(L_{N_u}=i-1),\qquad
 \mathbb E S_{N_t}(i)
 =\int_0^t\!\int_0^1 p_i(xs)\,dx\,ds
 =\int_0^t p_i(u)\log(t/u)\,du .
 \tag{2}
\]
Here \(L_m\) is the longest increasing subsequence length for a uniform size-\(m\) permutation. Sorting by either coordinate and taking relative ranks gives the same model.

For bounded rescaled argument, [Bornemann (2024), Theorem 4.1 and Eq. (4.6), part I](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/asymptotic-expansions-relating-to-the-distribution-of-the-length-of-longest-increasing-subsequences/9273815AFA378AB9E93EC57D15E194AA) prove the **unconditional** Poissonized expansion
\[
 \mathbb P(L_{N_u}\le l)
 =F_2((l-2\sqrt u)/u^{1/6})+O(u^{-1/3})
\]
uniformly for \((l-2\sqrt u)/u^{1/6}\) in any fixed compact interval. Here \(F_2\) is the smooth GUE Tracy–Widom distribution function. Subtract the expansions at \(l=i-1,i-2\). Their arguments differ by \(u^{-1/6}\); smoothness and the stated smaller error give
\[
 p_i(u)=u^{-1/6}F_2'((i-1-2\sqrt u)/u^{1/6})+O(u^{-1/3}).
 \tag{3}
\]
Only the unconditional Poissonized part of Bornemann is used, not his later de-Poissonization hypothesis.

## 3. Integrable, edge-scaled domination of the local probabilities

Write \(x=2\sqrt u\) and \(j=i-2\). The largest particle in the Plancherel configuration \(\{\lambda_a-a:a\ge1\}\) is \(L_{N_u}-1\); thus \(p_i(u)\) is the probability its largest particle is at \(j\). Use the [Borodin–Okounkov–Olshanski discrete Bessel process, Theorem 2 and Proposition 2.9](https://arxiv.org/pdf/math/9905032#page=4), whose kernel on the integer lattice is
\[
 K_x(k,l)=\sum_{m\ge1}J_{k+m}(x)J_{l+m}(x).
 \tag{4}
\]
It is a nonnegative contraction: convolution with the Bessel coefficients is unitary by the modulus-one Fourier multiplier \(\exp(i x\sin s)\), and (4) arises by projecting through that convolution onto the negative indices. The event “largest particle is at \(j\)” requires occupation at \(j\) and a void to its right. For any finite \(I\subset(j,\infty)\cap\mathbb Z\), conditioned on occupation at \(j\), the kernel on \(I\) is
\[
 K^j_I=K_I-\frac{K_{Ij}K_{jI}}{K_{jj}},
\]
by the determinantal inclusion formulas and the one-by-one Schur complement. If \(K_{jj}=0\) the event is impossible. Otherwise \(K^j_I\) is a nonnegative contraction, and the trace of the rank-one subtraction is at most 1 by \(\sum_k |K_{kj}|^2\le K_{jj}\). The conditional void probability is \(\det(I-K^j_I)\le e^{-\operatorname{tr}K^j_I}\). Exhausting the right half-line yields
\[
 p_i(u)\le K_{jj}\exp\left(1-\sum_{k>j}K_{kk}\right).
 \tag{5}
\]

Here are the required Bessel bounds, with constants independent of \(x\ge1\). For integer \(m\) use the usual Fourier integral of \(J_m(x)\). The second and third derivatives of its phase \(m s-x\sin s\) are \(x\sin s,x\cos s\). Subdivide into finitely many fixed arcs on each of which one has absolute value at least \(x/2\), and apply the corresponding order-two or order-three van der Corput bound. This gives \(|J_m(x)|\le C x^{-1/3}\) for every \(m\). If \(m\ge x\), shift the integral from \(s\) to \(s+iy\) with \(y=x^{-1/3}\) (the integrand is entire and \(2\pi\)-periodic). Its absolute value is bounded by
\[
 e^{x\sinh y-my}\, e^{x\sinh y(\cos s-1)}.
\]
The angular integral is \(O((x\sinh y)^{-1/2})=O(x^{-1/3})\), using \(1-\cos s\ge c s^2\) on \([-\pi,\pi]\). Also \(x(\sinh y-y)=O(1)\). Consequently
\[
 |J_m(x)|\le C x^{-1/3}\exp(-(m-x)/x^{1/3})\qquad(m\ge x).
 \tag{6}
\]
In addition there is a fixed interval of positive \(a\)'s on which \(J_m(x)\ge c x^{-1/3}\) for all large \(x\) and integers \(m=x+a x^{1/3}\). This is the ordinary positive Airy transition, for example the leading term of [DLMF 10.19.8](https://dlmf.nist.gov/10.19.E8). Directly, in the same Fourier integral take \(s=v x^{-1/3}\). For bounded \(v,a\) the scaled phase tends uniformly to \(a v+v^3/6\). For \(|s|\ge Lx^{-1/3}\), its derivative is positive and at least \(cL^2x^{1/3}\) on either monotone half of \([-\pi,\pi]\), since \(m\ge x\). The first derivative bound makes the scaled discarded integral \(O(L^{-2})\), uniformly. Hence the limiting function is \(2^{1/3}\operatorname{Ai}(2^{1/3}a)\), positive on some fixed interval of positive \(a\) (it is positive at zero and continuous).

It follows that for all large \(x\) and all \(k\le\lfloor x\rfloor\), \(K_{kk}\ge c x^{-1/3}\): there are a constant times \(x^{1/3}\) such positive Airy indices in (4). Thus for \(j<x\) the trace term in (5) is at least \(c(x-j)x^{-1/3}-C\). For the diagonal upper bound in (5), use the uniform estimate for the at most \((x-j)_+\) indices below \(x\) and the geometric sum of squares from (6) at and above \(x\). In particular, for universal constants \(c,C>0\),
\[
 p_i(u)\le C x^{-1/3}(1+|w|)e^{-c|w|},
 \qquad w=(j-x)/x^{1/3},\qquad x\ge1.
 \tag{7}
\]
For the bounded \(x\) range where the Airy lower bound was not asserted, the possible negative \(w\) are bounded as \(j\ge0\) for \(i\ge2\), so increasing \(C\) yields the same bound. The positive-\(w\) bound comes directly from (6). This use of the conditioned void estimate supplies a local \(x^{-1/3}\) prefactor on the lower tail too; a tail bound for the longest chain alone would not suffice.

## 4. Central asymptotic and removal of Poissonization

First take \(t\to\infty\) and \(i/\sqrt t\to\alpha\in(0,2)\) in (2). On \(0<u\le1\), the bound \(p_i(u)\le \mathbb P(N_u\ge i-1)\le u^{i-1}/(i-1)!\) makes the contribution at most \(O(\log t+1)/(i-1)!=o(i)\). For \(1\le u\) and \(x=2\sqrt u\le i/2\), (7) has \(w\ge c i^{2/3}\) for all large \(i\). The integral there is exponentially small times a polynomial in \(i\) and \(\log t\), thus also \(o(i)\).

In the remainder write \(x=i+i^{1/3}z\), with \(i/2\le x\le2\sqrt t\). Here \(x/i\) is bounded above and below, \(w=(i-2-x)/x^{1/3}\) differs from \(-z(i/x)^{1/3}\) by \(O(i^{-1/3})\), and \(\log(4t/x^2)\) is bounded uniformly over the integration domain. Dividing (2) by \(i\), with \(du=x\,dx/2\), the resulting integral is
\[
 \frac12\int
 [i^{1/3}p_i(x^2/4)]\,\frac xi\,\log(4t/x^2)\,dz .
\]
Its domain tends to the full real line. By (7) its integrand, extended by zero, is bounded by \(C(1+|z|)e^{-c|z|}\). By (3) the bracket converges for every fixed \(z\) to \(2^{1/3}F_2'(-2^{1/3}z)\), which integrates to one. Thus the normalized limit is \(\tfrac12\log(4/\alpha^2)=\log(2/\alpha)\).

For the deterministic size \(n\), realize all \(S_m(i)\) on a single stream of iid continuous labels. At fixed \(i\), adding a card never reassigns any previous card, so \(S_m(i)\) is nondecreasing in \(m\) and bounded by \(m\). Use independent counts \(N_-\) and \(N_+\) with respective means \(t_-=n-n^{7/12}\), \(t_+=n+n^{7/12}\). The comparisons are
\[
 \mathbb E S_{N_-}(i)-\mathbb E[N_-\mathbf1_{\{N_->n\}}]
 \le \mathbb E S_n(i)
 \le \mathbb E S_{N_+}(i)+n\,\mathbb P(N_+<n).
\]
Poisson tails give \(\exp(-c n^{1/6})\) for the two crossing probabilities; for the first error use Cauchy–Schwarz and \(\mathbb E N_-^2=O(n^2)\). Both errors are \(o(\sqrt n)\). As \(i/\sqrt{t_\pm}\to\alpha\), the two Poissonized means have the same leading term. This proves (1).

Finally by Aldous–Diaconis Proposition 9 and integrating Poisson weights,
\[
 c(i)=\sum_{m\ge0}\mathbb P(L_m=i-1)=\int_0^\infty p_i(u)\,du.
\]
The same substitution as above without the logarithm, divided by \(i\), gives limit \(1/2\). Outside \(i/2\le x\le 2i\), the small-\(x\) truncation is as before, and for \(x\ge2i\) the lower tail in (7) is exponentially decreasing in \(x^{2/3}\); hence the omitted contribution is \(o(i)\). This proves the fixed-pile-constant assertion.
