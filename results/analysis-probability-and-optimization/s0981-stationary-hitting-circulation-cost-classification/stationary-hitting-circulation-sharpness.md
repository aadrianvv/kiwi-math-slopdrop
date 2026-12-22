# Sharp limits of stationarity-based hitting-time comparison under circulation

**Prior and precise new assertions.** [Huang–Mao, J. Appl. Probab. 54 (2017)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-some-mixing-times-for-nonreversible-finite-markov-chains/CDAFF2D0FD19E5AF3BC4EF585F128819) and [J. Math. Anal. Appl. 468 (2018), 959–975](https://www.sciencedirect.com/science/article/pii/S0022247X18307005) already settled Aldous–Fill Conjecture 9.22 and established mean and Laplace-transform comparison for stationary hitting times as an antisymmetric perturbation increases; see also [Huang's 2018 slides, p. 21](https://math0.bnu.edu.cn/probab/Workshop2018/Lectures/July%2016-afternoon/6-Huang.pdf#page=21). We are not claiming those results, nor the skew-resolvent identity, as new. This note gives two exact sharpness statements for their order:

1. Ordinary stochastic dominance already fails for a positive lazy four-state discrete chain, at horizon three. Both the four states and horizon three are minimal, even without laziness.
2. For **every real moment order \(p>1\)** there is a positive-rate four-state continuous-time chain in which circulation strictly reduces the stationary mean hitting time but strictly increases its \(p\)-th moment. This happens in a single explicit one-parameter family of symmetric parts; only the parameter tuning depends on \(p\). Four states are again necessary, by the first statement and uniformization.

The direction of Laplace-transform order in these examples is the usual known one: the more nonreversible chain has larger \(\mathbb E_\pi e^{-sT}\) for every \(s>0\). Targeted searches for first-order/fixed-horizon and higher-moment counterexamples did not find these exact sharpness statements; the foundational positive comparisons are fully credited.

## 1. Minimal finite-time counterexample

Fix a nonempty proper target \(A\), put \(B=A^c\), and start each chain from its common positive stationary law \(\pi\). For a real one-parameter family \(P_\theta=Q+\theta K\) with \(Q=Q^*\) and \(K=-K^*\) in \(L^2(\pi)\), the stationary survival probability with \(T=\inf\{n\ge0:X_n\in A\}\) is
\[
 F_n(\theta)=\mathbb P_\pi(T>n)=\langle \mathbf1_B,(Q_B+\theta K_B)^n\mathbf1_B\rangle_\pi.
 \tag{1}
\]
Subscripts on matrices indicate principal submatrices. In every dimension, \(F_0,F_1\) are independent of \(\theta\), and \(F_2(\theta)=F_2(0)-\theta^2\|K_B\mathbf1_B\|_\pi^2\), by adjoint symmetry and skewness. Thus the earliest reversal horizon is at least three.

If \(|B|\le2\), first conjugate by \(\operatorname{diag}(\sqrt{\pi})\), turning \(Q_B+\theta K_B\) into an ordinary symmetric part plus an ordinary skew part and \(\mathbf1_B\) into \(w=(\sqrt{\pi_i})_{i\in B}\). For two vertices its off-diagonal entries are \(b+\theta k,b-\theta k\). In paths in \(B\), nonloop steps alternate. For an even number \(2j\) of nonloop steps, their total factor is \((b^2-\theta^2 k^2)^j\). For \(2j+1\), pair the path with its reversal: diagonal loop factors and the product of the two endpoint weights \(w_iw_j\) are the same, and the sum of nonloop factors is \(2b(b^2-\theta^2 k^2)^j\). Thus (1) is a polynomial in \(b^2-\theta^2 k^2\) with nonnegative coefficients. It decreases weakly in \(|\theta|\) over the allowed parameter interval. So reversal needs \(|B|\ge3\), or at least four total states. The one-vertex and empty-target complements are immediate. For continuous time the same dimension statement follows from uniformization with a common clock, since diagonal exit rates are unchanged by a skew perturbation.

For a concrete lazy four-state example take the states \(0,1,2,3\) and \(A=\{0\}\). First, the raw symmetric kernel \(Q\) has
\[
 Q_B=\frac1{10}\begin{pmatrix}7&1&1\\1&5&1\\1&1&3\end{pmatrix},\qquad
 (Q_{10},Q_{20},Q_{30})=(1,3,5)/10
\]
with \(Q_{0i}=Q_{i0}\) and \(Q_{00}=1/10\). Set
\[
 K_B=\frac1{200}\begin{pmatrix}0&15&-16\\-15&0&17\\16&-17&0\end{pmatrix},
 \qquad K_{i0}=-(K_B\mathbf1_B)_i,\quad K_{0i}=-K_{i0},\quad K_{00}=0.
\]
Then \(K\) has zero row and column sums, and \(Q+\theta K\) is entrywise positive and doubly stochastic for \(|\theta|\le1\). Use \(\widehat P_\theta=(I+Q+\theta K)/2\) as the actual lazy kernel. For the raw kernels put \(h=K_B\mathbf1_B=(-1,2,-1)^T/200\). The cubic expansion gives
\[
 F_3(\theta)-F_3(0)=
 -\frac{\theta^2}4\left(2(K_B Q_B\mathbf1_B)^Th+h^TQ_Bh\right)
 =\frac{69\theta^2}{400000}.
\]
Indeed \(K_BQ_B\mathbf1_B=-(5/2)h\) and \(h^TQ_Bh=(2/5)\|h\|^2\); the \(|B|\)-vector norm here is the ordinary Euclidean norm. Also \(F_2(\theta)-F_2(0)=-3\theta^2/80000\). By laziness,
\[
 \widehat F_3(\theta)-\widehat F_3(0)
 =\tfrac18\left(3[F_2(\theta)-F_2(0)]+F_3(\theta)-F_3(0)\right)
 =\frac{3\theta^2}{400000}>0
\]
if \(\theta\ne0\); meanwhile \(\widehat F_2(\theta)-\widehat F_2(0)<0\). This exhibits both directions of the tail comparison in one pair.

## 2. All higher moments in continuous time

Again take states \(0,1,2,3\), target \(\{0\}\), and uniform stationary distribution. Let the killed reversible generator be \(-S\) on \(B=\{1,2,3\}\), where
\[
 S=\begin{pmatrix}4&-1&-1\\-1&5&-1\\-1&-1&6\end{pmatrix},
 \qquad a=S^{-1}\mathbf1=\frac1{103}(42,35,30)^T .
\]
This determines symmetric rates \(2,3,4\) between \(1,2,3\) respectively and \(0\), and the row-sum-restoring diagonal at \(0\). Let the skew perturbation have
\[
 K_B=\frac1{100}\begin{pmatrix}0&30&-35\\-30&0&42\\35&-42&0\end{pmatrix}.
\]
Its kernel is exactly the span of \(a\). As above, balance its rows by prescribing \(K_{i0}=-(K_B\mathbf1)_i\), \(K_{0i}=-K_{i0}\), \(K_{00}=0\). All reversible off-diagonal rates in \(B\) are 1 and all target rates are at least 2, so the resulting generators have strictly positive off-diagonal rates for perturbation amplitude \(\theta\in[-1,1]\).

For \(s\ge0\), add symmetric rate \(s\) in each direction between each \(i\in B\) and the target, restoring row-sum zero by the diagonal. The killed generator becomes \(-S-sI+\theta K_B\), so its survival at time \(t\), from stationarity, is the original survival multiplied by \(e^{-st}\). Let \(h(t)=\mathbb P_0(T>t)-\mathbb P_1(T>t)\) for unapplied extra target rate \(s=0\), with subscripts now indicating \(\theta=0,1\). These survival probabilities have exponential tails (indeed both have a uniform strictly positive exit rate to state \(0\) while in \(B\)). Define the mean difference
\[
 d(s)=\int_0^\infty e^{-st}h(t)\,dt .
\]
Writing \(M=S+sI\), \(C=M^{-1/2}K_BM^{-1/2}\), this satisfies
\[
 4d(s)=\mathbf1^T M^{-1/2}[\,I-(I+C^*C)^{-1}\,]M^{-1/2}\mathbf1\ge0 .
 \tag{2}
\]
This is the classical symmetric-part identity for the inverse of a positive definite part minus a skew part:
\(\operatorname{Sym}(M-K_B)^{-1}=M^{-1/2}(I+C^*C)^{-1}M^{-1/2}\).
Here it also identifies the equality case of (2) as \(K_B M^{-1}\mathbf1=0\). It follows that \(d(0)=0\), while \(d(s)>0\) for every \(s>0\). Indeed if \(M^{-1}\mathbf1\) belonged to the span of \(a\), applying \(M\) would make \(\mathbf1+s a\) parallel to \(\mathbf1\), which is impossible since \(a\) is not constant.

The difference of \(p\)-th moments after adding target rate \(s\) is
\[
 M_p(s)=p\int_0^\infty t^{p-1}e^{-st}h(t)\,dt\qquad(p>1).
\]
To see that \(M_p(s)<0\) for some \(s>0\), use the Gamma identity, for \(z\ge0\),
\[
 \int_0^\infty y^{p-2}M_p(z+y)\,dy=p\,\Gamma(p-1)\,d(z).
 \tag{3}
\]
Absolute Fubini follows because integrating \(y^{p-2}e^{-yt}\) cancels \(t^{p-1}\), leaving the integrable bound \(p\Gamma(p-1)\int|h(t)|\,dt\). If \(M_p(s)\ge0\) for all \(s>0\), then (3) at \(z=0\), \(d(0)=0\), and continuity force \(M_p(s)=0\) for all \(s>0\). Now (3) at positive \(z\) contradicts strict \(d(z)>0\). Thus the circulation strictly increases the \(p\)-th moment for a suitable positive target rate, while strictly decreasing the first moment by (2). The old Laplace ordering holds throughout: at extra rate \(s\), the difference of the hitting-time Laplace transforms in favor of the higher-circulation chain is \(r\,d(s+r)>0\) at discount \(r>0\).

## References

The comparison whose scope is tested is [Huang–Mao (2017)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-some-mixing-times-for-nonreversible-finite-markov-chains/CDAFF2D0FD19E5AF3BC4EF585F128819), and [Huang–Mao (2018)](https://doi.org/10.1016/j.jmaa.2018.08.036), also [slides, pp. 21–23](https://math0.bnu.edu.cn/probab/Workshop2018/Lectures/July%2016-afternoon/6-Huang.pdf#page=21). The positive-definite/skew operator identity (2) is also used in [Duncan–Lelièvre–Pavliotis (2016), Lemma 3](https://doi.org/10.1007/s10955-016-1491-2) for diffusion asymptotic variance. The new points here are only the exact obstructions and their minimality.