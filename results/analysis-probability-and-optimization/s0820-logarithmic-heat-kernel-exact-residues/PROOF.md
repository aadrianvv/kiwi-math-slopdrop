# Alternating residues and sharp equivalents for logarithmic heat kernels

Research proof, 18 December 2026. Scope: the circle diagonal and the two interval endpoint diagonals. No claim about the remaining interior-angle problems.

## 1. Statements and exact priority

[Rosenzweig and Stanfill, arXiv:2606.04225v1](https://arxiv.org/abs/2606.04225v1), first posted 2 June 2026, already answer Maz'ya's circle meromorphic-continuation question, prove the interval analogues, and identify the possible poles and their coefficients. Their [Theorem 1.2 and Open Problem 1.3, p. 2](https://arxiv.org/pdf/2606.04225v1#page=2) concern the circle diagonal; their [Theorem 1.5 and Open Problem 1.6(i), p. 4](https://arxiv.org/pdf/2606.04225v1#page=4) concern the two endpoint diagonals of the interval. The [public TrureTuring proof with linked Lean formalization](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/ArithSums/LogLaplacianBellNonvanishing.html) already establishes nonvanishing in Open Problem 1.3 by a 2-adic argument. Its [problem page](https://www.trureturing.org/research/rosenzweig-stanfill-2026-open-problem-1-3-bell-nonvanishing/) explicitly leaves Open Problem 1.6(i) outside its scope; its separate even-angle-residue result concerns 1.6(iv), not the endpoints. Targeted searches on the exact problem number, arXiv identifier, and endpoint/Bell nonvanishing did not locate a prior solution of 1.6(i), or the real signs and equivalents below. The advance here is the endpoint nonvanishing and simultaneous real signs and sharp residue equivalents, **not** the original meromorphic continuation or first circle nonvanishing.

Let \(\gamma\) be Euler's constant, \(c=2\gamma+4\log 2\), and
\[
 D_k=\frac{4(2k-1)!\,\eta(2k)}{(2\pi)^{2k}},\qquad
 \eta(s)=(1-2^{1-s})\zeta(s).
\]
The circle diagonal has simple poles exactly at \(z_k=\tfrac12-k\), \(k\ge 0\). Its leading residue is \(e^{-c/2}/(2\pi)\); for \(k\ge1\) the sign is \((-1)^{k+1}\) and the residue is
\[
 (-1)^{k+1}\frac{e^{-c z_k}}{2\pi}\,(k-\tfrac12)D_k\,(1+o(1)).
 \tag{1}
\]
At either interval endpoint \(x=y=\pm1\), the simple poles are exactly \(t=2\) and \(t=-2,-4,-6,\ldots\). The leading residue is \(e^{-2\gamma}\), and for \(t_k=2-2k\), \(k\ge2\), the sign is \((-1)^{k+1}\) and the residue is
\[
 (-1)^{k+1}e^{-\gamma t_k}(k-1)D_k\,(1+o(1)).
 \tag{2}
\]
The estimates in (1) and (2) are as \(k\to\infty\). At each finite nonleading index the residue divided by its displayed signed main term is between \(7/81\) and \(155/81\). In particular this answers Open Problem 1.6(i) as stated, and proves the simultaneous Bell nonvanishing formulation in Rosenzweig–Stanfill's [Remark 2.7, p. 8](https://arxiv.org/pdf/2606.04225v1#page=8).

## 2. A coefficient inequality for the centered digamma series

Write \(a_j=(-1)^{j+1}D_j\) and \(A(u)=\sum_{j\ge1}a_j u^j\), as a formal power series. For every integer \(k\ge1\) and \(0<v\le k-\tfrac12\) we claim
\[
 [u^k]e^{vA(u)}=(-1)^{k+1}vD_k(1+\epsilon_k(v)),
 \qquad |\epsilon_k(v)|\le74/81,\qquad
 \sup_{0<v\le k-1/2}|\epsilon_k(v)|\longrightarrow0.
 \tag{3}
\]

Put \(D(u)=\sum_{j\ge1}D_j u^j\); changing \(u\) to \(-u\) gives \(A(-u)=-D(u)\). The linear exponential term at degree \(k\) is \(-vD_k\). For \(2\le r\le k\), comparison of the \(r\)-th term with the linear term gives
\[
 \frac{v^{r-1}}{r!D_k}[u^k]D(u)^r
 \le
 \frac{4^{r-1}v^{r-1}}{r!\,\eta(2k)}
 \binom{k-1}{r-1}\frac{(2k-2r+1)!}{(2k-1)!}.
 \tag{4}
\]
Indeed \(3/4\le\eta(2j)\le1\) by alternating-series bounds. There are \(\binom{k-1}{r-1}\) positive ordered compositions \(j_1+\cdots+j_r=k\). The product \(\prod_i(2j_i-1)!\) is largest for a permutation of \((k-r+1,1,\ldots,1)\): moving one unit from a smaller part exceeding one to a larger one increases the factorial product.

Cancel the \(r-1\) even factors in the factorial ratio against the binomial numerator. Since \(2v\le 2k-1\), (4) is at most
\[
 \frac{1}{\eta(2k)\,r!(r-1)!}
 \prod_{\ell=1}^{r-1}\frac{2k-1}{2k-2\ell+1}
 \le \frac{b_r}{\eta(2k)}, \quad
 b_r=\frac{2^r(2r-1)^{r-1}}{(2r)!(r-1)!}.
\]
The last inequality uses the maximum at \(k=r\) separately in each factor. Here \(b_2=1/2,\ b_3=5/36\), and, for \(r\ge3\),
\[
 \frac{b_{r+1}}{b_r}
 =\frac{1}{r(r+1)}
 \left(1+\frac{2}{2r-1}\right)^{r-1}
 <\frac e{12}<\frac14.
\]
Consequently the absolute sum of all terms other than the linear one, relative to that linear term, is at most \((4/3)(1/2+5/27)=74/81<1\).

For the equivalent it remains to show that the normalized contribution of each fixed \(r\ge2\) tends uniformly to zero. In the composition sum write \(m=\max_i j_i\) and \(q=k-m\). If \(q=r-1\), there are at most \(r\) such tuples and the factorial ratio is \(O_r(k^{-2(r-1)})\). Otherwise \(q\ge r\), and \(m\ge k/r\ge r\) for large \(k\). Merging the factorials of the remaining parts, via \((2a-1)!(2b-1)!\le(2(a+b)-1)!\), bounds the ratio by
\[
 \frac{(2m-1)!(2q-1)!}{(2k-1)!}
 =\frac{1}{(2k-1)\binom{2k-2}{2q-1}}
 =O_r(k^{-2r}),
\]
because the binomial index and its complement are both at least \(2r-1\). There are at most \(O_r(k^{r-1})\) such tuples. Multiplying by \(v^{r-1}=O(k^{r-1})\) gives \(O_r(k^{-(r-1)}+k^{-2})\). The summable majorant \((4/3)b_r\) now gives (3) by dominated convergence on the exponential degree \(r\). When \(k=1\) only the linear term exists.

## 3. Identification of the residues

The centered digamma expansion to any order \(N\) is
\[
 \psi(x+\tfrac12)=\log x+\tfrac12\sum_{j=1}^N a_j x^{-2j}
                    +O_N(x^{-2N-2})\quad(x\to+\infty).
 \tag{5}
\]
Indeed differentiating [the Gamma duplication formula, DLMF 5.5.5](https://dlmf.nist.gov/5.5.E5) gives \(\psi(x+1/2)=2\psi(2x)-\psi(x)-2\log2\). Applying [DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2) cancels the \(1/x\) term and gives the coefficient \((1-2^{1-2j})B_{2j}/(2j)=-B_{2j}(1/2)/(2j)\). The [Bernoulli cosine series, DLMF 24.8.1](https://dlmf.nist.gov/24.8.E1) gives \(-B_{2j}(1/2)/j=(-1)^{j+1}D_j\). Rosenzweig–Stanfill's equation (1.8) reads \(s^{(1)}_{2j}=a_j\). Their definition (1.5) is the exponential power-series coefficient definition of \(p_{\ell,S}(t)\); (5) also supplies the direct endpoint identification below without needing any Bell-polynomial shift identities.

For the circle the eigenvalues are \(\lambda_n=2\{\psi(n+1/2)-\psi(1/2)\}\), \(n\ge 0\), and the diagonal kernel is
\[
 K_1(z,\varphi,\varphi)=\frac1{2\pi}+\frac1\pi\sum_{n\ge1}e^{-z\lambda_n}.
\]
The summand from (5) equals
\[
 e^{-cz}n^{-2z}\left\{\sum_{j=0}^N n^{-2j}[u^j]e^{-zA(u)}
                            +O_{N,\mathcal K}(n^{-2N-2})\right\}
\]
uniformly on compact \(z\)-sets \(\mathcal K\). Subtracting the finite expansion produces a normally convergent holomorphic series on \(\Re z>-N-\tfrac12\); the removed terms sum to the respective \(\zeta(2z+2j)\) times the entire prefactors. At \(z=z_k\) only \(j=k\) has a singularity, with residue \(1/2\) in this zeta factor. Taking \(N\) large gives the residue
\[
 \frac{e^{-c z_k}}{2\pi}[u^k]e^{(k-1/2)A(u)} .
 \tag{6}
\]

For the interval, [eqs. (1.9)–(1.11), p. 3](https://arxiv.org/pdf/2606.04225v1#page=3) fix the half-factor in the kernel operator, the Legendre eigenvalues \(H_n\), and diagonal weights \(n+1/2\) at both endpoints. In fact \(P_n(\pm1)^2=1\). With \(q_n=n+1/2\), \(H_n=\psi(q_n+1/2)+\gamma\). Thus the finite asymptotic expansion for \(q_n e^{-tH_n}\) is
\[
 e^{-\gamma t}q_n^{1-t}\sum_{j=0}^N q_n^{-2j}[u^j]e^{-t A(u)/2};
\]
the normally convergent remainder is holomorphic on \(\Re t>-2N\). The \(n=0\) term may be retained as a separate entire function; summing the finite expansion over \(n\ge1\) gives \(\zeta(t+2j-1,3/2)\). Its pole is simple with residue \(1\) at \(t=2-2j\). Hence the residue at \(t=t_k\) equals
\[
 e^{-\gamma t_k}[u^k]e^{(k-1)A(u)} .
 \tag{7}
\]
This is also the coefficient in the endpoint equation of Theorem 1.5, by uniqueness of analytic continuation. The \(k=0\) coefficient is one; the \(k=1\) coefficient vanishes, so \(t=0\) is regular. Apply (3) to (6) for \(k\ge1\) and to (7) for \(k\ge2\), yielding all claims.

The two specific positive ranges \(v=k-\tfrac12\) and \(v=k-1\) thus come from the slope of the eigenvalue asymptotics and the different diagonal spectral weights. The general coefficient inequality (3) is independent of any heat-kernel continuation claim.