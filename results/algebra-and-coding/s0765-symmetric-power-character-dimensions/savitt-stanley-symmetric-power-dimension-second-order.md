# Exact conductor decomposition and sharp second term for the Savitt–Stanley dimension

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(D(n)\) be the dimension of the span of the characters of all symmetric powers of the defining \(n\)-dimensional permutation representation of \(S_n\), and set \(D(0)=1\). Put
\[
 b_i(x)=\frac{(1-x)^i}{1-x^i},\qquad
 R_s=\operatorname{span}_{\mathbb Q}\left\{\prod_i b_i(x)^{m_i}:\sum_i i m_i\le s\right\}.
\]
If \(j>s\), let \(a_{j,s}=\dim_{\mathbb Q}\{f(\zeta_j):f\in R_s\}\), where \(\zeta_j\) is a primitive \(j\)-th root. (The dimension does not depend on the root.)

**Theorem.** For every \(n\ge1\),
\[
 D(n)=\binom n2+1-\sum_{j=2}^n\bigl(\varphi(j)-a_{j,n\bmod j}\bigr).
 \tag{1}
\]
Moreover, as \(n\to\infty\),
\[
 D(n)=\frac{n^2}{2}
  -\frac{2\sqrt2}{3}\,\zeta(5/2)
    \prod_{p\ \mathrm{prime}}\left(1-\frac1p+\frac{(1-1/p)^{3/2}}p\right)
       n^{3/2}+o(n^{3/2}).
 \tag{2}
\]
The excess of the refined upper bound of Savitt–Stanley Proposition 2.1 over \(D(n)\) is exactly \(\sum_{j=2}^n[\min(\varphi(j),D(n\bmod j))-a_{j,n\bmod j}]\), hence nonnegative and \(O(n^{5/4})\). This gives a subleading estimate for their question below Corollary 2.2, not a sharp asymptotic for that smaller excess.

**Prior.** [Savitt–Stanley, EJC 7 (2000), R6](https://math.mit.edu/~rstan/pubs/pubfiles/119.pdf) give the exact rational-function formulation (Proposition 1.2), the refined cyclotomic upper bound (Proposition 2.1), a lower bound within \(O(n^{3/2})\) of \(n^2/2\) (Proposition 3.3), and the leading equivalence \(D(n)\sim n^2/2\) (Corollary 3.4). Their printed p. 4 asks about the difference from their refined upper bound. [Stanley's research recollection, item 119](https://math.mit.edu/~rstan/pubs/pubfiles/discussion.pdf#page=26) also records the exact enumeration as unresolved. [O'Donovan](https://arxiv.org/abs/1506.00184) studies separate wreath-product and Brauer variants. The full pole-layer filling and constant in (2), not the leading equivalence or top-pole upper-bound idea, are the claims. Exact-name, recent-paper and Cinna/Kiwi repository searches found no matching second term or conductor identity.

## 1. All nontop layers are full

At a permutation with cycle sizes \(\lambda_i\), the generating function for symmetric-power characters is \(\prod_i(1-x^{\lambda_i})^{-1}\). Counting fixed monomials proves this; the original character span has the same dimension as the span of these cycle-type columns. Multiplying all by \((1-x)^n\) makes this \(R_n\), since \(b_1=1\) can pad every product to exact weight \(n\). Rational and complex ranks agree. The common denominator is
\[
 Q_n(x)=\prod_{i=1}^n(1+x+\cdots+x^{i-1})
       =\prod_{j=2}^n\Phi_j(x)^{\lfloor n/j\rfloor}
\]
of degree \(\binom n2\). Every numerator over \(Q_n\) has degree at most \(\binom n2\), because the \(b_i\) are bounded at infinity. The ambient space has one constant and, for every \(j\ge2\), each of its \(\lfloor n/j\rfloor\) principal-part layers has dimension \(\varphi(j)\) over \(\mathbb Q\), by the usual partial fraction decomposition over irreducible polynomials.

Write \(m=\lfloor n/j\rfloor\), \(s=n-mj<j\). A product can have a pole of order \(m\) at \(\zeta_j\) only if it has \(m\) factors of \(b_j\): \(m\) factors with indices divisible by \(j\) already use \(mj\) weight, and replacing even one index \(j\) by a larger multiple would exceed \(n\). Thus the top-layer values obtained by multiplying by \(\Phi_j^m\) and evaluating at \(\zeta_j\) form a fixed nonzero field multiple of the evaluation of \(R_s\). This proves the upper bound in (1) with exactly \(a_{j,s}\) permitted top-layer dimensions.

For the lower bound it suffices to prove that, for each \(j\ge2\), the weight-\(\le j\) products using only indices \(<j\) evaluate onto \(\mathbb Q(\zeta_j)\). Indeed, for a nontop order \(1\le k<m\), the factor \(b_j^k\) leaves weight at least \(j\), so multiplying it by these products fills that entire layer. At order \(k=m\) use \(b_j^m R_s\) instead. For each layer choose lifts of a basis of its leading coefficients and add \(1\). Those lifts are linearly independent: in a putative relation take the largest conductor \(j\) present and then its highest chosen pole order \(k\), multiply by \(\Phi_j^k\), and evaluate at \(\zeta_j\). No products with all indices \(<j\) create a pole at \(\zeta_j\). This kills the layer's coefficients, and repetition finishes the argument.

For the sufficiency claim, \(j=2\) needs just constants, and \(j=3\) additionally \(b_2\). For \(j\ge4\) use
\[
 z=b_2(x)=\frac{1-x}{1+x},\qquad b_3(x)=\frac{4z^2}{z^2+3},\quad
 A=\lfloor j/2\rfloor,\quad B=\lfloor(j-2)/3\rfloor .
\]
The permissible \(z^a\) (\(0\le a\le A\)), \(b_3^b\) and \(z b_3^b\) (\(1\le b\le B\)) span every \(P(z)/(z^2+3)^B\) with \(\deg P\le A+2B\). Indeed their poles at \(z=\pm i\sqrt3\) distinguish the highest \(b\) in any relation: its leading numerator there is a nonzero common factor times \(c+d z\), which cannot vanish at both points unless both coefficients are zero. The polynomial powers then prove independence, and their number equals the ambient dimension \(A+2B+1\). A check of the six residues of \(j\bmod 6\) gives \(A+2B\ge j-2\ge\varphi(j)-1\) for all \(j\ge4\). The value \(z(\zeta_j)\) generates \(\mathbb Q(\zeta_j)\), since the Möbius change is invertible, and its denominator \(z^2+3\) is nonzero (the two roots correspond to primitive third roots of \(x\)). Thus evaluation of these fractions is onto. This proves (1).

## 2. Uniform top-rank estimate and saturation

For \(s<j\), the full polynomial-numerator space over \(Q_s\) has evaluation rank \(\min(\varphi(j),1+\binom s2)\). The denominator is nonzero at \(\zeta_j\). Its subspace \(R_s\) has codimension
\(\delta_s=1+\binom s2-D(s)=O((s+1)^{3/2})\), by the cited Savitt–Stanley lower bound. Consequently,
\[
 \min(\varphi(j),1+\tbinom s2)-\delta_s
   \le a_{j,s}\le\min(\varphi(j),D(s)).
 \tag{3}
\]
There is an absolute \(C\) such that for all sufficiently large \(j\), this evaluation is exactly onto whenever \(C\sqrt j\le s<j\). To see this, write \(d=\varphi(j)\), \(s_0=\lceil2\sqrt d\rceil\), so \(2s_0<j\) for large \(j\), and \(d\to\infty\). (For instance \(\varphi(j)\ge\sqrt{j/2}\) follows prime-power by prime-power.) By (3) the evaluated space \(W\) at weight \(s_0\) has dimension at least \(d-O(d^{3/4})>d/2\). Its pairwise products span \(\mathbb Q(\zeta_j)\): otherwise a nonzero rational linear functional \(\ell\) annihilates all products, but \((u,v)\mapsto\ell(uv)\) is nondegenerate on a field, and a subspace on which this bilinear form vanishes has dimension at most \(d/2\). Since \(R_{s_0}R_{s_0}\subset R_{2s_0}\), saturation follows, say with \(C=5\) after increasing the fixed lower threshold on \(j\).

Combining (1)–(3) thus gives
\[
 \binom n2+1-D(n)
 = \sum_{j=2}^n\left(\varphi(j)-\frac{(n\bmod j)^2}{2}\right)_+
    +O(n^{5/4}).                                            \tag{4}
\]
Indeed large \(j\) terms differ only if \(s=n\bmod j<C\sqrt j\), and on those terms the discrepancy is \(O(j^{3/4})\) by (3) and \(1+\binom s2=s^2/2+O(s+1)\). For \(k=\lfloor n/j\rfloor\) the contributing \(j\)'s lie in an interval of length \(C\sqrt n/k^{3/2}\) just below \(n/k\). The error is at most a fixed constant plus
\[
 O\left(\sum_{1\le k\le n}(n/k)^{3/4}(1+\sqrt n/k^{3/2})\right)=O(n^{5/4}).
\]
The exact formula for the gap from Proposition 2.1 follows by subtraction in (1); the very same bound from (3) and saturation applies to it.

## 3. The totient blocks and the constant

Fix a positive integer \(k\), put \(J=n/k\) and \(t_j=k(J-j)/\sqrt J\); the step in \(t_j\) is \(k/\sqrt J\). A nonzero summand of (4) with \(\lfloor n/j\rfloor=k\) has \(0\le t_j\le\sqrt2\). Conversely this entire short interval in \(j\) lies in that \(k\)-block for large \(n\), since \(k\) is fixed. Set \(X_j=\varphi(j)/j=\prod_{p\mid j}(1-1/p)\). Replacing \(j X_j\) by \(J X_j\) in that block costs \(O_k(n)\) after summation, as each of \(O_k(\sqrt n)\) terms changes by at most \(J-j=O_k(\sqrt n)\).

For a fixed prime cutoff \(P\), replace \(X_j\) with \(X_{j,P}=\prod_{p\le P,\ p\mid j}(1-1/p)\). Along the above interval of length \(\asymp_k\sqrt n\), the average absolute change is bounded by
\[
 O\left(\sum_{p>P}p^{-2}+O_k(n^{-1/2})\sum_{p\le n}p^{-1}\right).
\]
This follows from \(0\le X_{j,P}-X_j\le\sum_{p>P,\ p\mid j}1/p\) and counting multiples in the interval, with error at most one per prime. For fixed \(P\), each residue modulo \(\prod_{p\le P}p\) supplies a Riemann sum in \(t_j\). Thus as \(n\to\infty\) and then \(P\to\infty\), the block sum divided by \(n^{3/2}\) tends to
\[
 k^{-5/2}\,\mathbb E\int_0^{\sqrt2}(X-t^2/2)_+\,dt,
 \qquad X=\prod_p(1-1/p)^{I_p},
\]
where \(I_p\) are independent Bernoulli variables with success probabilities \(1/p\), by the Chinese remainder theorem. The existence and convergence of the product follow from \(\sum_p\mathbb E[I_p/p]<\infty\), and bounded convergence also applies to the integral. The factor \(k^{-5/2}\) is \(J\cdot(\sqrt J/k)/n^{3/2}\).

Uniformly over \(k\), each positive summand is at most \(n/k\); the contributing interval contains at most \(1+\sqrt{2n}/k^{3/2}\) integers. Thus the tail \(k\ge K\) contributes at most
\[
 O(n\log n)+O\left(n^{3/2}\sum_{k\ge K}k^{-5/2}\right).
\]
Finally the integral equals \(2\sqrt2\, X^{3/2}/3\), and independence gives the Euler product in (2). Summation over the blocks and (4) prove the claimed asymptotic.

## 4. Finite cross-check, not an input

The [offline BigInt cross-check](savitt-stanley-symmetric-power-dimension-replay.js) obtains all 34 printed values exactly from (1). For \(s=n\bmod j\), it forms the integer numerators \(\prod_{i=1}^s(1-x^i)/\prod_{\lambda_i\in\lambda}(1-x^{\lambda_i})\) over partitions of \(s\), reduces them modulo \(\Phi_j\), and computes their rational rank by integer row elimination with gcd cancellation. The evaluated denominator is invertible and does not change the rank. Independent mathematics above proves the result for every \(n\); the finite check is only for normalization.
