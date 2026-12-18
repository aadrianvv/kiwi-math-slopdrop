# Ruzsa's triple-sumset gap question: fixed iterated sums can have nearly linear gaps

[Ruzsa's Problem 26 in Montgomery and Vorhauer, *Some Unsolved Problems in Harmonic Analysis as found in Analytic Number Theory*, p.5](https://www.prometheus-us.com/asi/analysis2000/papers/montgomery_problems.pdf#page=5) asks whether \(A+A+A\) must have bounded gaps if \(A\) has positive asymptotic density. The answer is **no** for natural density, not just upper or lower density.

**Theorem.** For each fixed \(h\ge2\) there is \(A\subset\mathbb N\) with positive natural density and intervals \([b_j,b_j+L_j]\) disjoint from \(hA\), where \(L_j=b_j^{1-o(1)}\). More generally, for any prescribed \(\eta(x)\ge0\) tending to \(0\), the gaps can satisfy \(L_j\ge\eta(b_j)b_j\) for every stage. The set can depend on \(h\) and \(\eta\). Here \(hA\) permits repeated summands. This does not contradict a positive *natural lower density* bound on \(hA\): the gaps themselves are sublinear. Also, if \(A\) has positive natural density, gaps in \(hA\) always have length \(o(b)\) as their left endpoint \(b\to\infty\), since the single translate \((h-1)a_0+A\) is contained in \(hA\) for any fixed \(a_0\in A\).

The mechanism is to let one coordinate of a residue vector vary at each scale. All faster coordinates are kept near zero by periodic masks, and all slower ones are near zero automatically. A sum of \(h\) points cannot vary all \(h+1\) coordinates, while an entire far interval lies close to \((1/2,\ldots,1/2)\) in the same residue vector.

## 1. Construction and excluded intervals

Fix \(M=4h\) and \(\delta=M^{-h}\). Start at \(N_0=0\). At stage \(j\), let \(s=2Mj\) and \(K=s^2\). Choose a multiple \(q_1\) of \(2M^{h+1}\) with \(q_1>M(N_{j-1}+1)\) and \(q_1\ge e^{j^2}\). For \(1\le i\le h+1\) put \(q_i=K^{i-1}q_1\) (these moduli and the cuts below are stage-specific). Define
\[
 b_j=\tfrac12\sum_{i=1}^{h+1}q_i,\quad
 L_j=\lfloor q_1/10\rfloor,\qquad N_j=b_j+L_j.
\]
The cuts within \((N_{j-1},N_j]\) are \(T_i=s q_i\) for \(1\le i\le h\); set \(T_0=N_{j-1}\) and \(T_{h+1}=N_j\). They increase, because \(q_1>N_{j-1}\) and \(b_j\ge q_{h+1}/2>sq_h\).

In the band \(T_{i-1}<a\le T_i\) put \(a\) into \(A\) exactly when
\[
 a\bmod q_\ell<q_\ell/M\qquad(1\le \ell<i),\qquad
 a\equiv 0\pmod {M^{h+1-i}} .
 \tag{1}
\]
Every member built through stage \(j\) has \(\{a/q_\ell\}<1/M\) for all but at most one \(\ell\). Earlier-stage points have this for all \(\ell\) by the choice of \(q_1\). In band \(i\) the faster coordinates \(\ell<i\) obey it by (1). For each slower coordinate \(\ell>i\), we have \(a/q_\ell\le sq_i/q_{i+1}=1/s<1/M\); there are no slower coordinates in the last band. So only coordinate \(i\) can escape its small arc.

For each integer \(b\in[b_j,N_j]\), all its fractional coordinates \(\{b/q_i\}\) lie in \([1/2,3/4]\). At \(b_j\), the terms \(q_\ell/(2q_i)\) with \(\ell>i\) are integers (since \(K\) is even); the term \(\ell=i\) is \(1/2\), and lower terms total \(<1/(2(K-1))\). Moving to \(b\) adds at most \(1/10\) in any coordinate, so there is no carry. If \(b\) were a sum of \(h\) members of \(A\), all summands would be at most \(N_j\) by positivity, so the preceding coordinate property applies to each. Among \(h+1\) coordinates at least one is not exceptional for any of the \(h\) summands; there the sum of the fractional parts is \(<h/M=1/4\), with no carry. This is a contradiction. Thus the entire interval is permanently excluded.

Since \(b_j\asymp q_1 K^h\), \(L_j\asymp q_1\), \(K=O_h(j^2)\), and \(q_1\ge e^{j^2}\), this gives the nearly linear gap size. For the statement with \(\eta\), keep \(j,K\) fixed while choosing \(q_1\) sufficiently large. The ratio \(L_j/b_j\) then tends to a positive constant depending only on \(K,h\), while \(\eta(b_j)\to0\).

## 2. Exact density through all prefixes

For a fixed band \(i\ge2\), the condition (1) is a periodic mask of period \(q_{i-1}\) and **exact** period density \(\delta\). Indeed, the divisibility and the choice of \(q_1\) give \(q_1/M\) divisible by \(M^{h+1-i}\); each \(q_\ell/M\), for \(\ell\ge2\), is an integral number of \(q_{\ell-1}\)-periods since \(M\) divides \(K\). Starting with the residue modulo \(M^{h+1-i}\), each successive faster test therefore multiplies the density by exactly \(1/M\), and the product is \(M^{-(h+1-i)}M^{-(i-1)}=\delta\). The first band is just a \(\delta\)-density mask of the fixed period \(M^h\). A full or partial interval of one band has error at most its mask period, by counting complete periods with the correct density and a residual length less than the period.

Write \(E(n)=|\#(A\cap[1,n])-\delta n|\). At stage \(j\)'s endpoint the total within-stage error is at most \(M^h+\sum_{i=1}^{h}q_i\le 3q_h\), so
\[
 \frac{E(N_j)}{N_j}\le
 \frac{N_{j-1}}{N_j}+\frac{6}{K}\longrightarrow0 .
\]
For \(n\) inside the first band the new error is at most \(M^h\). For \(n\) inside band \(i\ge2\) the accumulated new error is at most \(M^h+\sum_{\ell=1}^{i-1}q_\ell\le3q_{i-1}\), while \(n\ge sq_{i-1}\), so the new relative error is at most \(3/s\). The inherited relative error is at most \(E(N_{j-1})/N_{j-1}\) when \(N_{j-1}>0\). It follows that \(E(n)/n\to0\) through **all** integers and \(d(A)=\delta>0\).

## Related scope

For upper Banach density, [Griesmer–Le–Lê (2023), §9 footnote 5](https://doi.org/10.1017/fms.2023.49) point out nonsyndetic triple sumsets from the piecewise-Bohr construction of [Beiglböck–Bergelson–Fish, Proposition 6.2](https://arxiv.org/pdf/0905.2278#page=15). That argument can use distinct summand sets and does not guarantee positive natural density or control of all prefixes.

[Ruzsa's work on difference sets](https://bpb-us-w2.wpmucdn.com/sites.uml.edu/dist/2/372/files/2021/06/Ruzsa_difference_sets_1985.pdf#page=12) gives Bohr-neighborhood results for iterated mixed-sign differences and a symmetric \(3A\) example not containing a Bohr neighborhood of zero. Neither is a statement about bounded gaps in the all-positive sumset of positive integers with a genuine natural density. Target-specific literature and connected repository searches found no earlier exact all-positive natural-density counterexample. The stages above do not leave intervals of unpopulated integers comparable in length to their starting points; the per-prefix calculation is needed to distinguish this from the immediate positive-upper-density examples.
