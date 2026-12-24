# Almost-sure supercritical growth of the extremal investor

## 1. Exact phase diagram

Fix α>1 and independent standard Gaussian variables ξ₁,ξ₂,… . In the extremal investor model let X₀=0, Y₁=ξ₁, X_n=Σ_{i≤n}Y_i, and
\[
Y_{n+1}=\xi_{n+1}+\alpha\,\Phi_n(Y),\qquad
\Phi_n(y)=\frac12\left(\max_{1\le k\le n} \frac1k\sum_{i=n-k+1}^n y_i
                       +\min_{1\le k\le n}\frac1k\sum_{i=n-k+1}^n y_i\right).
\]
These are exactly the max and min past secant slopes of [Angel–Benjamini–Virág, *Random Walks that Avoid Their Past Convex Hull*, ECP 8 (2003), §3, printed pp. 9–10](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1065/1065-3495-1-PB.pdf#page=4). After Conjecture 3 (the separate critical α=1 problem), the paper says that for α>1 “xₙ will blow up exponentially.” The following exact almost-sure result corrects that assertion.

**Theorem.** Almost surely X_n and all sufficiently late increments have a common eventually fixed sign, and
\[
\begin{array}{ll}
1<\alpha<2: &\displaystyle \lim_{n\to\infty}\frac{\log|X_n|}{\log n}=\frac{\alpha}{2-\alpha};\\[6pt]
\alpha=2: &\displaystyle \lim_{n\to\infty}\frac{\log|X_n|}{\sqrt n}=2;\\[6pt]
\alpha>2: &\displaystyle \lim_{n\to\infty}\frac{\log|X_n|}{n}=\log(\alpha/2).
\end{array}
\]
The two eventual signs have probability 1/2 by reflection symmetry. Thus the interval (1,2) is polynomial and the point α=2 stretched exponential. This concerns the one-dimensional extremal investor only, not the planar rancher or the unresolved critical regime α=1. Targeted searches by exact model and author names located no prior exact supercritical phase diagram.

## 2. Deterministic upper envelopes

Let A=α/2. The mapping Φ_n is monotone in each suffix average. If u_i is positive nondecreasing, its suffix maximum is u_n, its suffix minimum its full mean, so
\[
 \alpha\Phi_n(u)=A(u_n+\overline u_n),\qquad
 \overline u_n=n^{-1}\sum_{i=1}^n u_i.
 \tag{1}
\]
If |Y_i|≤C u_i for all i≤n then |αΦ_n(Y)|≤C A(u_n+\overline u_n) by monotonicity and reflection. Almost surely |\xi_n|=O(\sqrt{\log(n+2)}) by Gaussian tails and Borel–Cantelli.

For 1<α<2 choose p>\alpha/(2-\alpha)-1, u_n=n^p. Then \overline u_n/u_n→1/(p+1) and u_{n+1}/u_n→1; since A(1+1/(p+1))<1, the gap u_{n+1}−A(u_n+\overline u_n) is at least a fixed positive multiple of u_n for sufficiently large n.

For α=2 choose c>2 and u_n=e^{c\sqrt n}. Direct integral comparison yields
\[
 \overline u_n/u_n\sim\frac{2}{c\sqrt n},
 \qquad
 (u_{n+1}-u_n)/u_n\sim\frac{c}{2\sqrt n}.
\]
Indeed the integral of e^{c\sqrt x} is 2e^{c\sqrt x}(\sqrt x/c-1/c²) plus a constant, and the error between sum and integral is at most u_n. Thus the required gap is at least ηu_n/\sqrt n, η>0. For α>2 take r>A, u_n=r^n, so \overline u_n/u_n=O(1/n) and the gap is at least ηu_n.

In each case the gap dominates \sqrt{\log(n+2)}. Choose a sample-dependent C≥1 large enough to cover the finitely many initial increments and all subsequent innovations via the gap. Induction using (1) gives |Y_n|≤C u_n for every n. Sum the envelopes and send p,c or r down to threshold to obtain the three almost-sure upper bounds. This also supplies the full-path upper bounds before the eventual sign is established.

## 3. Anti-concentration finds a high tilted record

Keep ξ₂,ξ₃,… fixed and increase only ξ₁ by h>0. For every n the corresponding changes in increments satisfy
\[
 \Delta Y_i\ge h a_i,\qquad a_1=1,\quad a_{n+1}=\frac{\alpha}{n}\sum_{i=1}^n a_i.
 \tag{2}
\]
To see this, note that the a_i increase: a₂=α>1, and a_{n+1}/a_n=1+(\alpha-1)/n for n≥2. Under the induction hypothesis every suffix average increases by at least h times the *full* mean of a₁,…,a_n, the smallest suffix average for an increasing sequence. Hence both extrema increase by at least this much, and (2) follows. Consequently ΔX_n≥h A_n, where
\[
A_n=\sum_{i=1}^n a_i=\prod_{j=1}^{n-1}(1+\alpha/j)\asymp_\alpha n^\alpha.
\]
This identity follows by the recursion; the power equivalence also follows by summing \log(1+\alpha/j). Conditioning on ξ₂,…,ξ_n, the map ξ₁↦X_n has the deterministic lower increasing slope A_n. The preimage of an interval of length 2t has Lebesgue measure at most 2t/A_n. The bounded standard normal density gives
\[
\mathbb P(|X_n|\le t)\le C_\alpha t\,n^{-\alpha}. \tag{3}
\]
For any fixed δ∈(0,α−1), Borel–Cantelli on n=N=2^j implies \(|X_N|/N\ge N^{\alpha-1-\delta}\) eventually along these N. Take also δ<1/2 when α=2.

For each such N let σ=sign X_N, λ=|X_N|/(2N), and take T maximizing σX_k−λk on 0≤k≤N. Its value at N is positive, so T≥1 and for every j<T,
\[
 \frac{\sigma X_T-\sigma X_j}{T-j}\ge\lambda. \tag{4}
\]
Furthermore λ→∞ and T→∞ along the dyadic records: for each fixed finite prefix, positive objective value is impossible there once λ is large. These conclusions are samplewise, with T≤N, and give much more than a high *global* average: all suffix averages at the launch time have the desired sign and lower bound.

## 4. Restart under a padded increasing barrier

Fix one large record T from §3 and multiply the path/innovations by σ. For comparison, set v_i=λ for 1≤i≤T and append a nondecreasing positive profile v_n for n≥T (agreeing at T). We do **not** require the old increments themselves to dominate λ: (4) gives domination of every old suffix sum, and that is sufficient. At any future n, a suffix entirely after T compares by individual increment domination; a suffix extending before T uses its terminal part before/at T, which is a suffix ending at T, and its post-T individual comparisons. Thus all suffix averages at n dominate those of v. If
\[
 A(v_n+\overline v_n)-v_{n+1}\ge|\xi_{n+1}|\quad(n\ge T),
 \tag{5}
\]
induction from time T gives σY_n≥v_n for every n>T. Also σX_T≥λT by (4) with j=0, so this controls the sign of X_n thereafter.

**Polynomial regime.** Choose \(0<p<\alpha/(2-\alpha)-1\) and \(v_n=\lambda(n/T)^p\) for n≥T. The padded prefix is at least the extension of that power profile to 1≤i≤T. Hence \(\overline v_n\ge v_n/(p+1)\) by \(\sum_{i=1}^n i^p\ge\int_0^n x^p\,dx\). Since A(1+1/(p+1))>1 and \(v_{n+1}/v_n\to1\), the left side of (5) is ≥ηv_n for all n≥T if T is large. With |\xi_n|≤C\sqrt{\log(n+2)} and T large, \(\sqrt{\log(n+2)}(n/T)^{-p}\le C_p\sqrt{\log(T+2)}\) uniformly for n≥T (the function decreases for large n). Since λ≥N^{\alpha-1-\delta}/2≫\sqrt{\log(T+2)} and T≤N, (5) holds. The increments over the last half of a sufficiently long prefix are then ≥ constant times n^p, so \(\liminf\log|X_n|/\log n\ge1+p\).

**Stretched-exponential regime α=2.** Choose \(0<c<2\) and \(v_n=\lambda e^{c(\sqrt n-\sqrt T)}\) for n≥T. The padded prefix again only increases the mean from the full exponential formula. The estimates of §2 now give \(\overline v_n-(v_{n+1}-v_n)\ge\eta v_n/\sqrt n\) for all n≥T large, since \(2/c>c/2\). Uniformly for n≥T, \(\sqrt{n\log(n+2)}\,e^{-c(\sqrt n-\sqrt T)}\le C_c\sqrt{T\log(T+2)}\), by eventual decrease. The record satisfies λ≥N^{1-\delta}/2≫\sqrt{T\log(T+2)}, since δ<1/2 and T≤N. Thus (5) holds and the last increment gives \(\liminf\log|X_n|/\sqrt n\ge c\).

**Exponential regime α>2.** Choose \(1<r<A\) and \(v_n=\lambda r^{n-T}\) for n≥T. Then the left side of (5) is ≥(A−r)v_n. It dominates \(|\xi_{n+1}|\) uniformly for n≥T once λ≫\sqrt{\log(T+2)}, as holds along the records. The last increment gives \(\liminf\log|X_n|/n\ge\log r\).

For each fixed comparison parameter, sufficiently large records meet all the conditions. Just one comparison forces eventual sign of both X_n and Y_n. Taking a countable sequence of parameters tending to each threshold gives the asserted full lower rates, regardless of which sufficiently large record was used for each comparison.