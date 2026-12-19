# The temporal large-deviation spectrum of random-walk hull face counts

Use the hypotheses and notation of the [exact limsup companion](qiao-steele-concave-majorant-exact-almost-sure-limsup.md): iid atomless increments of positive finite variance or in a nondegenerate stable domain of attraction of index \(1<\alpha<2\), centered by the increment mean. Let \(\rho=\lim_n\Pr(S_n>0)\), \(r=1-\rho\), and \(I_r(u)=u\log(u/r)-u+r\). Write \(u_r>r\) for the root \(I_r(u_r)=1\). With probability one, simultaneously for all the indicated \(u\),
\[
\begin{split}
 \lim_{N\to\infty}\frac{\log\#\{n\in[N,2N]:F_n^+/\log n\le\rho+u\}}{\log N}
    &=1-I_r(u), &&0<u\le r,\\
 \lim_{N\to\infty}\frac{\log\#\{n\in[N,2N]:F_n^+/\log n\ge\rho+u\}}{\log N}
    &=1-I_r(u), &&r\le u<u_r .
\end{split}                                                       \tag{1}
\]
The lower-hull statements swap \(\rho\) and \(r\). No count at the two extreme thresholds \(u=0,u_r\) is asserted. This is a pathwise temporal census, distinct from fixed-horizon large deviations. In particular all interior rare levels occur a polynomial number of times in every large block, not just at isolated subsequences. It is one package with the Qiao–Steele exact liminf and limsup, not a second answer to their question.

We first work with \(C_n\), the number of negative upper-hull slopes. At the end shift by the all-horizon positive-count limit \(\rho\) from the [liminf companion](qiao-steele-concave-majorant-sharp-almost-sure-liminf.md). Counts in the reversed finite walk use positive slopes throughout.

## 1. Negative tilted moment from finite permutation cycles

For a fixed slope set \(D\), put \(p_\ell=\Pr(S_\ell/\ell\in D)\) for the reversed-increment walk. Let \(C_{D,k}\) be the number of slopes in \(D\) at horizon \(k\), and \(C_{D,k}^{\le M}\) count only its faces of length at most \(M\). For \(0<z<1\), the marked uniform permutation cycles from [Abramson–Pitman, Theorem 1](https://arxiv.org/pdf/1011.3262) give
\[
 \mathbf E z^{C_{D,k}}\le \mathbf E z^{C_{D,k}^{\le M}}
  =[x^k]\frac{1}{1-x}\exp\left[(z-1)\sum_{\ell\le M}\frac{p_\ell x^\ell}{\ell}\right].
                                                                    \tag{2}
\]
Indeed, at cycle length \(\ell\), independently over disjoint cycles given the lengths, the tilt multiplies the weight \(1/\ell\) by \(1+(z-1)p_\ell\mathbf1_{\ell\le M}\). The exponential formula for labelled permutations then gives (2), with no denominator since the unweighted coefficient of \((1-x)^{-1}\) equals one.

The coefficient on the right is the degree-at-most-\(k\) sum of coefficients of the exponential. The full sum is the value at \(x=1\). Its omitted part has absolute value at most
\[
 e^{-k/M}\exp\left[(1-z)\sum_{\ell\le M}
                           \frac{p_\ell e^{\ell/M}}{\ell}\right]
      \le e^{-k/M}(M+1)^{C_z}.                                     \tag{3}
\]
This follows by coefficientwise absolute domination by the exponential with \(1-z\) in place of \(z-1\), and then weighting by \(x=e^{1/M}\). Thus the error is superpolynomial in the block scale \(N\) when \(k/M\ge N^\kappa\) for any fixed \(\kappa>0\). Nothing about independence of the *finite* cycle counts was assumed.

For the band union \(D_i=[s_i,1)\) and cutoff \(L_i\) of the limsup companion, take \(M=\lceil N^{i d_0+\eta/2}\rceil\). For every \(k\ge L_i\) the omitted intensity \(\sum_{\ell>M}p_\ell/\ell\) is \(O(1)\), by the moment/Potter tail above \(T_i=N^{i d_0}\). Consequently, for any fixed \(0<v<r\), choosing \(z=v/r\) gives the finite fresh-suffix bound
\[
 \Pr\{C_{D_i,k}\le i\lceil v d_0\log N\rceil\}
       \le N^{-I_r(v) i d_0+o(1)},\qquad k\ge L_i.                 \tag{4}
\]
Indeed \(\mathbf E z^{C_{D_i,k}}\le N^{(z-1)r i d_0+o(1)}\) by (2)–(3), and on the stated event \(z^{C}\ge z^{i\lceil v d_0\log N\rceil}\). The error is uniform in \(k\) and over the finitely many bands. For the empty union use 1.

## 2. Marginal upper bounds give upper bounds on both frequencies

All arguments work on a geometric sequence of integer scales \(N\), in any fixed-length proportional time interval \(n\in[N,cN]\), \(c>1\). The upper band-count tail from the limsup companion, or its factorial generating bound on the entire positive reversed slope count, gives
\[
   \Pr(C_n\ge u\log n)\le N^{-I_r(u)+o(1)},\qquad u>r,
\]
uniformly on the interval. For \(0<u<r\), use (2)–(3) with \(D=(0,\infty)\), \(M=\lfloor N^{1-\varepsilon}\rfloor\), and \(z=u/r\). The truncated intensity is \((r(1-\varepsilon)+o(1))\log N\) since \(p_\ell\to r\). This gives
\[
   \Pr(C_n\le u\log n)\le
           N^{-I_r(u)+(1-z)r\varepsilon+o(1)}.                    \tag{5}
\]
Here \(\varepsilon>0\) can be arbitrarily small and fixed. Thus the relevant rare count in the block has expected size at most \(N^{1-I_r(u)+o(1)}\) at logarithmic precision. More explicitly, for any tolerance in that exponent, first take \(\varepsilon\) small in (5), then Markov's inequality at an exponent slightly larger than the mean upper bound has summable error on geometric blocks. This proves the claimed upper exponents almost surely.

## 3. Counted archived-window successes give both lower bounds

For \(r<u<u_r\), choose \(v>u\) with \(I_r(v)<1\), and \(\theta<1\) close enough to 1 that \(v\theta>u\). The exact count event in the limsup companion uses \(v\) in place of its tilt parameter \(u\). Its number of successful horizons after the transfer to the true walk is at least \(N^{1-\theta I_r(v)+o(1)}\) almost surely in each sufficiently large geometric block: (7) there gives at least half the expected archive successes, and the fresh-older-tail estimate spoils at most a quarter of that expectation. Each success gives at least \((v\theta+o(1))\log N\) actual negative slopes. Let \(v\downarrow u,\theta\uparrow1\) through a deterministic sequence of valid choices.

For \(0<u<r\), choose instead \(0<v<u\). Then \(I_r(v)<r<1\). Use exactly the same archived event, requiring each of its \(J\) band counts to equal \(\lceil v d_0\log N\rceil\). The marked-Poisson conditional localization and the height buffer apply unchanged: their only parameter input is the bounded conditional multiplier of the marks per band. The one-window upper bound uses (4) with \(i=J,k=L\); the lower bound is the same exact Poisson conditioning. In the near-pair bound discard the later event's low bands exactly as before. Its first \(i(k)\) retained band counts are now bounded above by the specified sum; (4) applies since \(k\ge L_{i(k)}\). Thus the same variance estimate and the same fresh-older-tail transfer again give at least \(N^{1-\theta I_r(v)+o(1)}\) true successes. At all such horizons the total actual count in the tested union is **exactly** \(J\lceil v d_0\log N\rceil\), because the support fence preserves the relevant maxima.

The untested slopes have uniformly negligible cost as \(\theta\uparrow1\). Slopes at least \(1\) have bounded factorial intensity, so their count is \(o(\log N)\) simultaneously at all the horizons in the block, by Chernoff, union and Borel–Cantelli. Slopes in \((0,s_J)\) have fixed-horizon factorial intensity at most \((r(1-\theta)+o(1))\log N+O(1)\): below length \(N^\theta\) use the near-zero interval estimate of the limsup companion, and above it use \(p_\ell\le\Pr(S_\ell>0)\to r\). Choose \(w_\theta>r(1-\theta)\) with \(I_{r(1-\theta)}(w_\theta)>2\) and \(w_\theta\to0\) as \(\theta\uparrow1\). The same Chernoff/union argument bounds every horizon's untested small-slope count by \(w_\theta\log N\) eventually almost surely. Therefore if \(\theta\) is sufficiently close to 1 that \(v\theta+w_\theta<u\), all the true successes lie below \(u\log n\). Let \(v\uparrow u,\theta\uparrow1\) through valid choices. This proves the lower exponent on the low side.

The common endpoint \(u=r\) has exponent one on both sides by approaching it from the proved ranges and using the deterministic upper bound \(O(N)\). Monotonicity and continuity of \(I_r\) give the statements simultaneously for every \(u\) from a countable dense set. The positive-count convergence shifts the threshold from \(C_n/\log n\) to \(F_n^+/\log n\), using arbitrarily small fixed bracketing errors. For arbitrary integer \(N\), bound \([N,2N]\) from outside by at most two successive dyadic blocks (including endpoints) and from inside by a full mesh block between successive powers of \(4/3\), with integer endpoints. The estimates on these two geometric meshes have the same exponents. This gives (1) with unrestricted \(N\). Negate the increments for the other hull.
