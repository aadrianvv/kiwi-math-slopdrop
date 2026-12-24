# Chalk–Moser–Erdős coprime boxes: exact normal order and the adversarial density profile

[Erdős, *On an elementary problem in number theory* (1958), pp. 5–8](https://www.renyi.hu/~p_erdos/1958-06.pdf#page=1) attributes to Chalk and Moser the question of estimating the least side \(f(x)\) such that for every \(y\ge x\), the square \([x,x+f(x)-1]\times[y,y+f(x)-1]\) contains a coprime pair. The universal quantification over \(y\) is explicit in [Erdős’s 1966 restatement, §II.4](https://www.renyi.hu/~p_erdos/1966-20.pdf#page=15). The printed 1958 p. 5 says \(f(x)/\log\log x\to0\) off a zero-density sequence, without a proof. The normal order is instead 1 for that ratio. This does **not** determine the maximum of \(f(x)\) up to \(X\), where the old lower and upper scales are different. The same 1958 paper, pp. 7–8, proves the ordinary \(6/\pi^2\) square coprime density uniformly in \(y\) at side \(h\gg\log x/\log\log x\) with diverging ratio. For typical \(x\) we give the exact entire transition at \(h\asymp\log\log x\), including its worst translate.

[Adhikari–Granville (2009), *Visibility in the plane*, Lemma 1](https://dms.umontreal.ca/~andrew/PDF/VisibleLatticePts.pdf#page=7) use a related estimate for coprime counts in one row, for a different problem of constructing small observer sets. [Martineau (2022)](https://arxiv.org/abs/1804.06486) gives local GCD and visibility laws viewed from a random point, not a minimum over all translations of the other coordinates. For \(d=2\), the row-density law below is the classical totient-ratio law of [Schoenberg (1928)](https://doi.org/10.1007/BF01181156). The new ingredient is exact simultaneous CRT allocation of the large-prime capacity and the resulting adversarial profile. Focused searches did not locate this profile or the corrected normal order of the named \(f(x)\).

## 1. Statement

Fix \(d\ge2\). Take \(x\) uniform on the integers in \([X,2X]\) and \(L=\log\log X\). Let \(h_1,\ldots,h_d\to\infty\) be integer side lengths bounded by \(L^A\) for a fixed \(A\), and write \(H=\max h_j\) and \(K=\prod_{j=2}^d h_j\). For an integer translate \(\mathbf y=(y_2,\ldots,y_d)\), \(y_j\ge x\), let \(C_{\mathbf y}\) count primitive points, i.e. tuples with gcd 1, in the box with first interval \([x,x+h_1-1]\) and the other intervals \([y_j,y_j+h_j-1]\). Introduce the independent prime variables
\[
 \mathbb P(B_p=1)=1/p,\qquad
 V_d=\prod_p (1-p^{-(d-1)})^{B_p}.
\]
The product is positive a.s., since the expected sum of the absolute log factors is finite. Its expectation is \(\prod_p(1-p^{-d})=1/\zeta(d)\).

**Theorem.** If \(K/L\to\kappa\in[0,\infty]\), the set of attainable fractions \(\{C_{\mathbf y}/(h_1K): y_j\ge x\}\) converges in probability, in Hausdorff distance, to
\[
 \left[\ \mathbb E\!\left[(V_d-1/\kappa)_+\right],\
             \frac1{\zeta(d)}\ \right],
 \tag{1}
\]
with lower endpoint 0 at \(\kappa=0\) and \(1/\zeta(d)\) at \(\kappa=\infty\). At \(\kappa=0\) the minimum count is exactly zero with probability tending to one. In addition, the collapsed interval at \(\kappa=\infty\) holds without the polylogarithmic width bound whenever \(h_1\le X\), all \(h_j\to\infty\), and \(K/L\to\infty\).

In particular define \(f_d(x)\) as the least common side guaranteeing a primitive point for every \(\mathbf y\) as above, so \(f_2=f\). Then
\[
 f_d(x)\sim(\log\log x)^{1/(d-1)}\quad\text{in natural density}.
 \tag{2}
\]
For side \(\lfloor\tau(\log\log X)^{1/(d-1)}\rfloor\), \(\tau>0\), the exact limiting minimum fraction is \(\mathbb E[(V_d-\tau^{-(d-1)})_+]\). The statement about maxima and intervals refers to freely chosen, unbounded \(y_j\ge x\), as in Erdős’s worst-translate quantifier, not to sampling a random vertical translate.

## 2. The simultaneous row capacities

Put \(\omega_{>H}(a)=\#\{p>H:p\mid a\}\). Uniformly over the \(h_1\) consecutive rows, with probability tending to one,
\[
             \omega_{>H}(x+i)=(1+o(1))L,\qquad 0\le i<h_1 .
 \tag{3}
\]
Here is an elementary moment proof. Choose a fixed integer \(s>A+2\) and count only primes \(H<p\le X^{1/(4s)}\). For each \(i\), the joint divisibility moments of any at most \(2s\) distinct such primes are \(1/\prod p+O(1/X)\), uniformly in \(i\), by counting a residue class over an interval of length \(X+O(1)\). Expand the centered \(2s\)th moment (centered by \(\sum1/p\)) and compare to independent Bernoulli variables with means \(1/p\). The total expansion error is \(O_s(X^{-1/2})\): at most \(X^{1/2}\) tuples times \(O_s(1/X)\), also for repetitions by expanding in the corresponding distinct divisibility indicators. In the independent sum only tuples in which every prime occurs at least twice survive. The absolute centered moments of a Bernoulli variable of orders \(2,\ldots,2s\) are at most \(1/p\), so the sum is \(O_s(1+(\sum1/p)^s)=O_s(L^s)\). Mertens’s prime harmonic estimate gives \(\sum_{H<p\le X^{1/(4s)}}1/p=L+o(L)\), since \(H\le L^A\); each \(x+i\le3X\) has only \(O_s(1)\) prime divisors above \(X^{1/(4s)}\), by multiplying them. For each fixed positive tolerance, the exceptional probability per row is therefore \(O_s(L^{-s})\) with a tolerance-dependent constant. A union bound proves (3).

## 3. CRT realizes the full finite range after fixing small primes

Fix \(x\) and the residues of all \(y_j\) modulo all \(p\le H\), an assignment \(\rho\). This determines the number \(R_i(\rho)\) of cells in row \(a=x+i\) surviving all those primes. Write \(L_i=\omega_{>H}(a)\). A prime \(p>H\) divides at most one row and can be common to at most one cell, since no side exceeds \(H\). It can be forced to cover *any* desired cell in its row by selecting the \(d-1\) coordinate residues for that prime; or it can be disabled by choosing a residue missing its interval in any one free coordinate. The available primes in different rows are distinct. Thus, using the Chinese remainder theorem coordinate by coordinate, the attainable counts for the fixed assignment \(\rho\) are **all integers** between
\[
       \sum_i (R_i(\rho)-L_i)_+
           \quad\text{and}\quad \sum_i R_i(\rho).
 \tag{4}
\]
For the lower endpoint choose distinct primes for as many different surviving cells as possible in each row; for intermediates choose any smaller total number of such assignments, disabling the remaining large primes. Only the finitely many primes dividing some first-coordinate row need be considered. All coordinates \(y_j\) can then be made \(\ge x\) by adding sufficiently large multiples of their CRT modulus.

## 4. Small-prime row profile and negligible medium loss

Fix \(z\) and \(Q_z=\prod_{p\le z}p\), and let
\[
     V_{d,z}(a)=\prod_{\substack{p\le z\\p\mid a}}(1-p^{-(d-1)}).
\]
The count surviving primes \(\le z\) in a row \(a\) is \(K V_{d,z}(a)+O_d(KQ_z/\min_{j\ge2}h_j)\), uniformly over all shifts. On complete products of length-\(Q_z\) coordinate periods, this is the CRT fraction: at prime \(p\mid a\) a single residue vector among \(p^{d-1}\) is forbidden. The remainder consists of points with at least one coordinate in an end piece of length \(<Q_z\). As \(a\) runs through any \(h_1\) consecutive rows, \(V_{d,z}(a)\) is \(Q_z\)-periodic, and its average against any \([0,1]\)-valued function has error \(O(Q_z/h_1)\) compared with its average over the period. In that period the divisibility bits are independent Bernoulli \(1/p\).

Let \(M_z(x)\) be the upper bound on all cells removed by medium primes \(z<p\le H\) formed by summing, over those primes, the number of rows they divide times \(\prod_{j\ge2}(h_j/p+1)\). This bound is uniform over assignments and actual translates. The expected number of row multiples of \(p\) is at most \(h_1(1/p+O(1/X))\), so
\[
 \mathbb E_x\frac{M_z(x)}{h_1K}
 \le \sum_{z<p\le H}(1/p+O(1/X))\prod_{j\ge2}(1/p+1/h_j)
 \ll_d \sum_{p>z}p^{-2}+\frac{\log\log(3H)}K+\frac{H}{X}.
 \tag{5}
\]
In the product expansion the only term without a free-coordinate \(1/p\) has coefficient \(1/K\); every other term has at least a second \(1/p\) after multiplying by the row factor. This handles even very unequal widths.

If \(\kappa>0\), the last two terms of (5) tend to zero. For fixed \(z\), the maximum endpoint in (4) differs from \(h_1^{-1}\sum_i V_{d,z}(x+i)\), after division by \(h_1K\), by at most the end-piece error plus \(M_z/(h_1K)\). The normalized minimum endpoint similarly differs from
\[
       \frac1{h_1}\sum_{i<h_1}\big(V_{d,z}(x+i)-L/K\big)_+
\]
by at most the same errors plus \(\max_i|L_i-L|/K\), using the 1-Lipschitz property of the positive part. By (3) the last error tends to zero in probability. Both comparisons hold simultaneously for every \(\rho\). Use periodic averaging first, then let \(z\to\infty\) to apply dominated convergence to \(V_{d,z}\downarrow V_d\) and make the Markov bound from (5) arbitrarily small. The lattice mesh \(1/(h_1K)\) tends to zero. This proves (1) in these regimes.

If \(\kappa=0\), with high probability every \(L_i\ge K\) by (3), so the lower endpoint of (4) is zero for every \(\rho\). For the upper endpoint, let \(h_*=\min_{j\ge2}h_j\), and fix one free coordinate with that width. Choose residues modulo each \(h_*<p\le H\) so that \(p\) misses the entire interval in that coordinate; this is possible since \(h_*<p\). For remaining medium primes \(z<p\le h_*\), each free factor \(1/p+1/h_j\le2/p\), so the expectation in (5) with this upper cutoff is \(O_d(\sum_{p>z}p^{-d})+o(1)\), without the \(K\gg L\) condition. For this single fixed assignment the upper endpoint approaches \(1/\zeta(d)\); no other assignment can exceed the small-prime survivor count, whose limiting upper bound is the same. By (4) the entire interval is attained in the limit, with exact zero minimum.

When \(h_1\le X\) and \(K/L\to\infty\), the small-prime analysis still applies. For an upper bound on the fraction removed by all primes \(p>z\), sum the expectation in (5) up to \(3X\), which covers every prime dividing a row. Expanding the product gives \(O_d(\sum_{p>z}p^{-2}+L/K+L/X+1/K)\): the \(O(1/X)\) row error multiplies terms with either at least one \(1/p\), summing \(O(L)\), or no \(1/p\), with coefficient \(1/K\). This bound is uniform in \(\mathbf y\). After \(z\to\infty\) the fractions all tend to \(1/\zeta(d)\) in probability over \(x\), proving the additional assertion.

## 5. Normal order and the literal 1958 claim

For side \(h=\lfloor(1-\epsilon)L^{1/(d-1)}\rfloor\), (3) yields \(L_i\ge h^{d-1}=K\) in every row with probability tending to one, so an empty primitive box really exists by (4). For \(h=\lceil(1+\epsilon)L^{1/(d-1)}\rceil\) the \(\kappa=(1+\epsilon)^{d-1}\) lower endpoint in (1) is strictly positive, hence every translate has a primitive point with probability tending to one. To see positivity, for every \(\eta>0\) there is positive probability that \(V_d>1-\eta\): forbid all \(B_p=1\) up to a large fixed cutoff and use the small expected log tail beyond it, independent of the initial forbidden bits. Thus \(\operatorname*{ess\,sup}V_d=1\). The two bounds prove (2) on dyadic intervals, and hence in natural density by summing dyadic shells (and using \(\log\log x=L+o(1)\) uniformly on each). In dimension two this contradicts the displayed density-zero-exception assertion on 1958 p. 5, not the worst-case bounds of that paper.
