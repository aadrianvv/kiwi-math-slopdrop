# Almost all pair sums can lie in a progression-free part of a thin sumset

**Theorem.** There are finite sets \(A\subset\mathbb Z\) of cardinalities \(n\to\infty\) and sets \(S\subseteq A+A\) with no nonconstant three-term arithmetic progression such that
\[
 |A+A|\le n\exp\!\left(O\!\left(\frac{\log n}{\log\log n}\right)\right),
 \qquad
 \frac1{n^2}\sum_{s\in S}|\{(a,b)\in A^2:a+b=s\}|\ \longrightarrow\ 1.
\]
In fact \(A\) itself can also be three-term-progression-free. This refutes the explicit statement proposed by Croot and Solymosi in [Croot–Lev (2007), Problem 7.3](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=22) ([second author-hosted copy](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=23)) for every fixed target mass \(0<\varepsilon<1\) and every fixed proposed doubling exponent \(\delta>0\). At the endpoint of mass exactly one, every represented sum belongs to \(S\), so \(2a,a+b,2b\) is a nonconstant progression for any distinct \(a,b\in A\), without a doubling hypothesis. No claim is made for bounded doubling.

## 1. An almost-full shell for pair sums on one sphere

Let \(d\to\infty\), \(m=\lfloor d^{1/10}\rfloor\) and \(w=\lceil d^{4/5}\rceil\). Choose \(R\) for which
\[
 E=\{x\in\{-m,\ldots,m\}^d:\|x\|_2^2=R\},\qquad
 N=|E|\ge(2m+1)^d/(dm^2+1).
\]
For independent uniform \(x,y\in E\), \(\|x+y\|_2^2=2R+2\langle x,y\rangle\). Conditional on both vectors of coordinate magnitudes, the signs on nonzero coordinates are independent and fair, separately in the two vectors. Indeed every choice of these signs lies in \(E\) and has the same weight in the uniform law; zero coordinates do not affect inner products. Thus the inner product has conditional mean zero and conditional variance at most \(dm^4\). A pair is called bad if \(\big|\|x+y\|_2^2-2R\big|>w\). Chebyshev gives
\[
 \frac{\#\{\text{bad ordered pairs in }E^2\}}{N^2}
 \le\eta_d:=4dm^4/w^2=O(d^{-1/5}).
\]

## 2. One large syndrome class still has almost all its pair sums in the shell

Take a prime \(q\) with \(4m<q<8m\), using Bertrand's postulate, and \(t=2w<d\) for large enough \(d\). Let
\[
 \ell=\left\lceil2t\log_q(dq)\right\rceil,\qquad Q=q^\ell .
\]
Select a uniformly random \(\ell\times d\) matrix \(H\) over \(\mathbb F_q\), with independent entries. A fixed nonzero vector has zero \(H\)-image with probability \(Q^{-1}\). The number of nonzero vectors of Hamming weight at most \(t\) is at most \((t+1)(dq)^t\), where Hamming weight is the number of nonzero coordinates. With probability \(1-o(1)\) the kernel therefore contains no such vector. Also \(\log Q=O(d^{4/5}\log d)=o(d)\), and in particular \(Q/N=o(1)\).

For each syndrome \(s\in\mathbb F_q^\ell\) use the cell \(E_s=\{x\in E:H(x\bmod q)=s\}\). Every pair of **distinct** points of \(E\) has equal syndrome with probability \(Q^{-1}\), since its difference vector is nonzero modulo \(q\). Diagonal pairs can be counted separately at cost at most \(N\). If \(Z(H)\) denotes the number of bad ordered pairs which belong to a common cell, linearity of expectation gives
\[
 {\mathbb E}Z(H)\le \eta_d N^2/Q+N.
\]
Markov's inequality gives probability at least \(3/4\) for \(Z(H)\le4(\eta_d+Q/N)N^2/Q\). Fix an \(H\) satisfying that bound and the preceding kernel condition. For this particular \(H\) we have \(\sum_s|E_s|^2\ge N^2/Q\) by Cauchy–Schwarz. Cells of size less than \(N/(2Q)\) contribute at most \(N^2/(2Q)\) to that sum. Averaging the bad proportions with weights \(|E_s|^2\) over the remaining cells therefore gives a cell \(A_0=E_s\) of size at least \(N/(2Q)\) with bad proportion at most \(8(\eta_d+Q/N)=o(1)\). This is an individual cell for a matrix already satisfying the distance condition; no independence after conditioning on the cell is assumed.

## 3. No progressions in the shell sums, and integer conversion

Let
\[
 S_0=\{u\in A_0+A_0: |\|u\|_2^2-2R|\le w\}.
\]
By construction \(S_0\) captures \(1-o(1)\) of ordered pair sums. Every \(u\in S_0\) has syndrome \(2s\). If distinct \(u,v\in S_0\), their residue difference is nonzero because coordinates of \(u-v\) lie in \([-4m,4m]\), with \(q>4m\). The syndrome difference is zero. Hence \(u-v\) has at least \(t+1\) nonzero integer coordinates and \(\|u-v\|_2^2>2w\). But if \(u-h,u,u+h\) all belong to \(S_0\), then
\[
 2\|h\|_2^2
 =\|u-h\|_2^2+\|u+h\|_2^2-2\|u\|_2^2\le4w.
\]
This precludes every nonzero step. Likewise the exact sphere containing \(A_0\) has no nonconstant three-term arithmetic progression, by the same identity with \(w=0\) without any code condition.

The homomorphism \(x\mapsto\sum_{j=1}^d x_j(8m+1)^{j-1}\) is injective on the entire integer box \([-4m,4m]^d\): add \(4m\) to each coordinate to recognize ordinary digits. This preserves all the sum representations in question and reflects equations \(u_1+u_3=2u_2\) on \(S_0\), as both sides are in that box. The images \(A,S\) thus have the asserted progression and weight properties. If desired they can be made nonnegative by translating \(A\) and translating \(S\) by twice the same amount.

Finally \(n\ge (2m+1)^d/[2Q(dm^2+1)]\), while \(|A+A|\le (4m+1)^d\). Thus
\[
 \log n=(1/10+o(1))d\log d,\qquad
 \log(|A+A|/n)\le d\log((4m+1)/(2m+1)) + O(d^{4/5}\log d)=O(d).
\]
Since \(d=O(\log n/\log\log n)\), these are the required estimates; in particular \(n\to\infty\). For any fixed \(0<\varepsilon<1,\delta>0\) these examples eventually meet both hypotheses in the original question, while \(S\) avoids all nonconstant three-term progressions.

## 4. Prior scope and ingredients

The lattice sphere and no-carry embedding are [Behrend's 1946 construction](https://doi.org/10.1073/pnas.32.12.331). [Elkin, §§3–4](https://arxiv.org/abs/0801.4310) thickens a sphere to a thin annulus and rules out short directions by removal to build a large unweighted progression-free set. [Alon–Moitra–Sudakov, §2](https://doi.org/10.4171/JEMS/398) give a geometric construction of dense graphs using concentration of pair distances and separately a coding construction; their conclusion concerns edge partitions into induced matchings rather than an arithmetic-progression-free set of sums. Here the syndrome filter removes all short progressions in the entire selected shell while the *weighted same-cell averaging* shows that one additive fiber retains almost all its ordered-pair mass there. This weighted guarantee is essential to the literal question and is not a counting claim merely about \(|S|/|A+A|\). [Solymosi's Theorem 1.1](https://doi.org/10.1017/S0963548306007516) has a bounded restricted-doubling hypothesis, and the results guaranteeing progressions in an entire sumset do not require them inside an arbitrary part \(S\). A targeted search for the exact Croot–Solymosi problem and these related mechanisms did not find a prior proof of the stated conclusion.
