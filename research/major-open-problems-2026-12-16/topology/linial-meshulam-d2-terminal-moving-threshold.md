# The dimension-two last-torsion law at moving thresholds above onset

**Corollary.** Fix \(0<\alpha<1/120\) and a deterministic sequence \(c_n\to c_2\) with \(c_n\ge c_2+n^{-\alpha}\). In the unmodified triangle-birth Linial–Meshulam process, let \(p_{\rm last}\) be the supremum of parameters with nonzero integral \(H_1\) torsion, and let \(\Xi\) be the intensity from the [fixed supercritical terminal theorem](linial-meshulam-d2-terminal-all-supercritical.md). Then
\[
  \lim_{n\to\infty}\Pr(np_{\rm last}\le c_n)=e^{-\Xi(c_2+)},
  \qquad
  \Xi(c_2+)=\int_0^{t_*}\frac{z(q)\mathcal L'(z(q))}{q}\,dq,
  \quad z(q)=\frac{-q\log q}{1-q},
\]
where \(t_*\) is the Linial–Peled smaller fixed point at the homology threshold, characterized by \(3(1-t_*)+(1+2t_*)\log t_*=0\) in \((0,1)\). Numerically the limiting probability of some torsion after these moving thresholds is about \(0.195802\%\). This says nothing at \(c_n=c_2\), inside the excluded band, or about the law of the critical burst.

**Proof.** Write \(L_n=np_{\rm last}\). For every fixed \(\delta>0\), \(c_n<c_2+\delta\) eventually, so by the fixed terminal theorem
\[
 \liminf_n\Pr(L_n>c_n)\ \ge\ 1-e^{-\Xi(c_2+\delta)}.
\]
Let \(\delta\downarrow0\).

For the matching upper bound, fix \(C>3.12\). The [polynomial window theorem](linial-meshulam-d2-polynomial-window.md), particularly its uniform structural bound, old-pair heavy exclusion and integral restoration, gives elementary-two torsion and uniform tightness of minimum original leading detector sizes at every realized time in \([c_2+n^{-\alpha},C]\). The previously checked large-density tail bounds the event \(L_n>C\). Outside a limiting error arbitrarily small by choosing fixed support cutoff \(M\), any torsion time in \([c_n,C]\) must have a bounded original leading detector there. Enumerate naked seed types of size at most \(M\); for every present bounded seed independently of the detector choice, erase just its prescribed faces and retain its bounded marked private and public incidence explorations at \(C\). Their uniform no-collision event and the integral public blocker imply the same necessary proxy interval test as in the marked theorem, with private size cap \(K\ge M\) and public cap \(L\). The bound is valid for any possibly random witness time in \([c_n,C]\); it makes no test of rational-shadow validity at selected times.

For fixed caps and finite seed-type list, the factorial-moment marked convergence is at the fixed upper cap \(C\), hence independent of the moving observation boundary. In the limit each finite endpoint has a continuous law at \(c_2\) and \(C\); the independent mandatory/private/public endpoints do not coincide at finite relevant values. Thus testing interval intersection with \([c_n,C]\) converges to testing it with \([c_2,C]\). Formally, away from a band of width \(\varepsilon\) around \(c_2\) or any endpoint equality, the event is unchanged for large \(n\), and the band error tends to zero as \(\varepsilon\downarrow0\). Censored marks above \(C\) do not create endpoint coincidences inside the test range. Let \(K,L\) grow with \(M\) fixed, as nested limits after the finite-sample convergence. The limiting tree portability probability is the smallest fixed point, continuous at and just below \(c_2\): \(2c_2t_*(1-t_*)<1\) on this branch. Thus the same no-atom and stability comparisons hold when removing the caps. The expected qualifying interval count converges by the positive convergent seed series as \(M\to\infty\), and then \(C\to\infty\) gives \(\Xi(c_2+)\). The independent whole-tail bound sends the finite-sample \(L_n>C\) error to zero. This proves \(\limsup_n\Pr(L_n>c_n)\le1-e^{-\Xi(c_2+)}\), as required.

In particular, no time-uniform *lower* validation was necessary: the lower bound used only fixed later thresholds. No rank-path convergence at the moving endpoint is asserted.
