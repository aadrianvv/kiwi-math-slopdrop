# Very unequal random words: exact fixed-fraction large-alphabet shape

Research draft, 17 December 2026. A companion to the sparse-alphabet profile result, but in an anisotropic regime where one axis remains discrete at the natural local scale. Not the original order of limits in Bukh–Dong's quadratic-edge conjecture.

Let W_k(n,m) be the longest common subsequence of independent uniform k-ary words of lengths n and m, and let B_k(n,m) be the longest strictly increasing chain in an independent Bernoulli(1/k) n×m array. For every fixed A<∞,
\[
 \sup_{n\ge1,\ 0\le m\le Akn}
 \frac{|\mathbb E W_k(n,m)-\mathbb E B_k(n,m)|}{n}
   =O_A(k^{-1/7}(\log k)^{3/7}).                            \tag{1}
\]
In particular for every fixed α≥0, as k,n→∞ at arbitrary relative rates with m/(kn)→α, W_k(n,m)/n converges in mean and probability to
\[
 \psi(\alpha)=
 \begin{cases}2\sqrt{\alpha}-\alpha,&0\le\alpha\le1,\\
 1,&\alpha\ge1.\end{cases}
\]
Writing Γ_k(α)=lim_{n→∞} E W_k(n,⌊αkn⌋)/n, the same approximation Γ_k(α)=ψ(α)+O_A(k^−1/7(log k)^3/7) is uniform for 0≤α≤A. Thus \(\lim_{\varepsilon\downarrow0}\lim_{k\to\infty}(1-\Gamma_k(1-\varepsilon))/\varepsilon^2=1/4\), and the same sharp deficit holds along ε=ε_k↓0 with ε_k²≫k^−1/7(log k)^3/7. It does not show the reverse iterated limit. The power in (1) is only the consequence of a basic block comparison, not a sharpness assertion.

## 1. Finite block comparison

In an r×s box, the r short-word letters are distinct except on an event of probability at most r(r−1)/(2k). Conditioned on any fixed distinct letters, each long-word column is independent and has places e_i of exactly one match, each with probability 1/k, or no match otherwise. This law is the same for every distinct short word. Compare it to the independent product of r Bernoulli(1/k) bits. The categorical law exceeds the product law only at singleton configurations: at zero \((1-1/k)^r\ge1-r/k\), at e_i the product law is (1/k)(1−1/k)^(r−1), and at multi-matches the categorical mass is zero. Its total variation distance is therefore
\[
 (r/k)[1-(1-1/k)^{r-1}]\le r(r-1)/k^2.
\]
For r=0 the claim is interpreted as zero. The joint array distance is at most r²/(2k)+s r²/k² by coupling columns and allowing short-word collision failure. Since any chain length lies between 0 and r, on r≤M+1, s≤k(M+1) the two expected chain lengths differ by at most \(\eta_k r\), where \(\eta_k=O(M^3/k)\) for M≥1.

## 2. Transfer by exact anisotropic cuts

For fixed n,m put T=kn+m, q=⌈T/(kM)⌉, with M a positive integer. An increasing chain can be visited by a nondecreasing lattice path from (0,0) to (n,m), with a designated pair of consecutive positive unit coordinate steps between u−(1,1) and u for each matched u. The pairs do not overlap since matches are strictly increasing in both coordinates. Give a step in the short coordinate weight k, and a long-coordinate step weight 1. At thresholds j kM, 1≤j<q, put a cut at the first path vertex whose cumulative weight is at least the threshold, and append the endpoint. Every cut overshoots by at most k−1; if the last such cut is at the endpoint a zero final block is harmless. Every successive rectangle determined by these exact cuts has sides ≤M+1 and k(M+1). Each cut inside a designated two-step pair loses at most one match; all others are contained in the exact block intervals (lower cut, upper cut] in both lanes.

Let τ run over all such cut types realizable by some path (not necessarily a matching path). Each type is a list of q coordinate increment pairs; there are at most \(((M+2)(k(M+1)+1))^q\) types. For either model X=W or X=B, write S^X_τ for the sum of the q local optima of its exact blocks. They concatenate, even with zero sides, so
\[
 \max_\tau S^X_\tau \le X_k(n,m)\le q+\max_\tau S^X_\tau.     \tag{2}
\]
The upper bound uses an optimal chain and the path just described; for q=1 there is only the two endpoints and equality with its one block. Fixed cuts partition the positions in each word, and sum of their short side lengths is n. Therefore the block comparison gives \(|E S^W_\tau-E S^B_\tau|\le \eta_k n\) uniformly over τ.

To compare each expected maximum to its maximum mean, for either model and a fixed τ forbid a position from being used, keeping all cuts unchanged. In the word model the independent inputs are the letters; a forbidden position lies in at most one exact block (within its lane), so the decrease is ≤1, and the sum of decreases is ≤2S^W_τ: an optimum in each block certifies all positions whose deletion decreases its height. In the independent array the inputs are cells, and the corresponding factor is 1. In both cases S^X_τ is (2,0)-self-bounding, and is at most n. [Boucheron–Lugosi–Massart, 2009, Theorem 1](https://doi.org/10.1214/EJP.v14-690) gives log E exp[λ(S^X_τ−E S^X_τ)]≤Cλ²n for 0<λ≤c. If T≥kM and m≤Akn, then q≤2T/(kM)≤2(1+A)n/M; applying Jensen to the sum of the mgfs gives
\[
 \mathbb E\max_\tau S^X_\tau-\max_\tau\mathbb E S^X_\tau
 \le C\lambda n + \lambda^{-1}O_A(n\log(kM)/M).
\]
Use λ≈√(log(kM)/M) when M≫log k. If T<kM, use the exact single block with no maximum penalty and no lost matches. Thus (2) proves the uniform error bound \(O_A(M^3/k+\sqrt{\log(kM)/M}+1/M)\) after division by n. Take \(M=\lfloor k^{2/7}(\log k)^{1/7}\rfloor\) for (1).

## 3. Bernoulli shape transfer and the joint limit

For fixed p∈(0,1) the independent strict Bernoulli shape is
\[
 g_p(a,b)=
 \begin{cases}
 (2\sqrt{pab}-p(a+b))/(1-p),&p<\min(a/b,b/a),\\
 \min(a,b),&\text{otherwise}.
 \end{cases}
\]
This is [Seppäläinen, 1997](https://doi.org/10.1214/aoap/1043862416); the directly accessible primary [Basdevant–Gerin, 2019, Proposition 1.8 and the h=(1,1) specialization, p.1146](https://alea.math.cnrs.fr/articles/v16/16-43.pdf#page=6) gives the formula and convergence in mean for the exact strict two-axis model. For p=1/k and (a,b)=(1,αk), the middle regime is \(k^{-2}<\alpha<1\), with formula \((2\sqrt{\alpha}-\alpha-1/k)/(1-1/k)\); outside it gives \(\alpha k\) below and 1 above. The difference from ψ is uniformly O(1/k). Combining (1) and Fekete for the word prefix expectations gives Γ_k and the uniform approximation. In the near-one consequence use \(1-\psi(1-\varepsilon)=(1-\sqrt{1-\varepsilon})^2\sim\varepsilon^2/4\).

Here is an independent check that the aspect limit holds at arbitrary joint growth, not just n→∞ first. Let H(n,t) be the longest strict chain from independent rate-one Poisson clocks on n integer rows during (0,t]. Put h=−log(1−1/k). Occupancy of column time bins of length h on each row is exactly the independent Bernoulli array. A strict grid chain is a strict time chain, giving \(B_k(n,m)\preceq H(n,mh)\). Conversely shift the points of row i by i h on a stationary realization of the Poisson clocks on the full line. A strict chain of H(n,(m−n)h) for m≥n then fits in (0,mh], and successive shifted times differ by more than h so occupy distinct bins. The shifted clocks still have independent stationary rate-one laws. Thus
\[
 H(n,((m-n)h)_+)\preceq B_k(n,m)\preceq H(n,mh).
\]
Write \(G(t)=\lim_{n\to\infty} E H(n,tn)/n\), which exists by superadditivity and ≤1. For fixed t>0 take m=⌊tn/h⌋ for the upper comparison and m=⌈tn/h+n⌉ for the lower. Then \(g_{1/k}(1,t/h)\le G(t)\le g_{1/k}(1,t/h+1)\). Rounding at most one column is harmless. As k→∞ both bounds converge to ψ(t), since kh→1. Hence G(t)=ψ(t), including G(0)=0. In a joint n,k sequence the two time slopes in the squeeze tend to α; monotonicity and continuity of ψ (and the trivial zero lower bound at α=0) imply \(E B_k(n,m)/n\to\psi(\alpha)\). Finally (1) transfers the mean, and conditional variance tensorization for the one-optimum deletion certificates gives Var W_k(n,m)≤2E W_k(n,m)≤2n, proving concentration in the stated regime.

## 4. Exact prior boundary

[Bukh–Dong, arXiv:2009.05869v2](https://arxiv.org/pdf/2009.05869v2#page=2), Theorem 1 bounds their γ_{k,ε} between 1−8ε² and 1−ε²/72 for 0<ε<1/60; this does not identify any fixed-ε large-k limit. The sharp lower in their Theorem 2 assumes ε≤c/(k log k), a different regime. Their Theorem 5 particle estimate uses L≫k³ for asymptotic precision; their §2 route calibrates L of order dk/ε² while requiring d≪k^{1/3}, not the fixed-ε range. Their literal conjecture on p.2 is lim_{k→∞}γ′_k=1/4 where γ′_k is first defined by ε↓0 at fixed k. An absolute approximation in (1) does not imply that conjecture at ε much smaller than its square-root error. The sharp Bernoulli formula is prior; [Kiwi–Loebl–Matoušek, 2005](https://arxiv.org/pdf/math/0308234) compares the uniform word and independent point models at comparable side lengths, not asymptotic aspect ratio αk. Targeted primary searches found no fixed-α exact shape for the genuine random word model; that is not certified priority.
