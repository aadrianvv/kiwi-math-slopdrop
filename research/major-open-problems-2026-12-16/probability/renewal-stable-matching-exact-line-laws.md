# Stable matching of renewal points: exact distances and critical tails

This companion extends the one-dimensional Poisson calculation to arbitrary atomless positive iid gaps, including bounded support and infinite mean. Put a point at 0, use independent iid gaps of law \(\mu\) in both directions, and give all points independent colors with probabilities \(p_i\in(0,1)\). Only different colors may match. When \(\mu\) has finite mean this is precisely the Palm law of the stationary renewal process; for infinite mean the statement simply uses the specified renewal point at 0. Write \(X\) for its stable matching distance, with \(\infty\) for an unmatched point. Put
\[
 Q_c=\sum_{\substack{m\ge1\\m\ {\rm odd}}}\frac{c^m}{m}\,\mu^{*m},\qquad
 \widehat Q_c(s)=\operatorname{atanh}(c\widehat\mu(s)),\quad 0<c\le1,\ s>0.
\]
These are locally finite atomless measures, since \(\widehat\mu(s)<1\) for \(s>0\).

**Theorem.** For two colors, define \(v=(\sqrt{p_1},\sqrt{p_2})^{\mathsf T}\), \(J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), \(c=2\sqrt{p_1p_2}\), and \(B(t)=\tfrac12 Q_c([0,t])\). Then the exact conditional tail is
\[
                      \mathbb P_i(X>t)=\frac{(e^{-B(t)J}v)_i^2}{p_i}.
\]
For every \(k\ge2\) equally likely colors it is
\[
                    \mathbb P_i(X>t)=\exp\{-2(k-1)Q_1([0,t])/k\}. \tag{1}
\]
In the equal case the first surviving gap to the right of 0 conditional on survival through cutoff \(t\) converges in law to a finite \(Z\); the successor has the same color with probability tending to one. Its Laplace transform is
\[
 \mathbb E e^{-sZ}=\frac{1-L(s)}{1+L(s)},\qquad
        L(s)=\left(\frac{1-\widehat\mu(s)}{1+\widehat\mu(s)}\right)^{1/k}. \tag{2}
\]
If \(1-\widehat\mu(s)\sim s^\alpha\ell(1/s)\), with \(0<\alpha\le1\) and slowly varying \(\ell\), (1) and (2) give the sharp equivalents
\[
 \mathbb P_i(X>t)\sim
    \left(\frac{e^{-\alpha\gamma}\ell(t)}{2t^\alpha}\right)^{(k-1)/k},
 \qquad
 \mathbb P(Z>t)\sim
    \frac{2^{1-1/k}}{\Gamma(1-\alpha/k)}
                 \,\frac{\ell(t)^{1/k}}{t^{\alpha/k}} . \tag{3}
\]
In particular for finite mean \(m_\mu\) use \(\alpha=1,\ell=m_\mu\), giving the same sharp leading distance amplitude as for Poisson rescaled by \(m_\mu\).

The one-color unmarked triple-merge interval recursion and odd-convolution coefficients have a close precedent in [Faggionato–Roberto–Toninelli (2014), Theorem 2.6, Remark 2.7, and Lemma 7.2](https://doi.org/10.1214/12-AAP917). The statements here are colored matching laws and use the matrix normalization; they do not address the asymmetric rule allowing red-red matches, or arbitrary unequal probabilities with three or more colors. See the accompanying Poisson manuscript for exact priority distinctions from [Holroyd–Pemantle–Peres–Schramm (2009)](https://www.numdam.org/item/AIHPB_2009__45_1_266_0.pdf) and [Holroyd–Martin–Peres (2020)](https://arxiv.org/pdf/1708.04519).

## 1. Well-defined finite cutoffs even for bounded gaps

For each fixed cutoff \(T\), if \(\mathbb P(\mu>T)>0\), the original large gaps split the problem into finite pieces on either half-line and the full line. Otherwise choose two disjoint bounded intervals of gap lengths \(I_{\rm short}<I_{\rm long}\) with positive probabilities, the latter with positive lower endpoint, and the former entirely below \(T\). Such intervals exist because \(\mu\) is atomless, positive, and supported on \((0,T]\) in this case. Prescribe a finite block of disjoint compatible adjacent pairs with gaps in \(I_{\rm short}\), and gaps between pairs and at both ends in \(I_{\rm long}\). Each prescribed pair is necessarily accepted: no other incident edge can precede it. Choose enough pairs that their deletion creates a gap longer than \(T\). No edge of length \(\le T\) can cross the entire prescribed block, and no edge involving one of its vertices except its own forced pair can be accepted. One may therefore remove the forced pairs first, run the finite cutoff algorithm between such blocks, and restore their prescribed matches with their original lengths. Infinitely many disjoint candidate blocks occur in each direction independently with fixed positive probability. This construction forces the result in any stable matching, by greedily checking each finite remaining piece. It is unchanged at smaller cutoffs since longer edges never affect shorter decisions; alternatively prove this through the finite-piece construction at the larger cutoff. All finite edges have distinct lengths almost surely because any two distinct intervals of indices give different sums of iid atomless gaps. There are surviving points arbitrarily far to either side at each finite cutoff: in the first case two adjacent gaps \(>T\) suffice, and in the bounded case prescribe the same isolated-pair blocks on both sides of a singleton with two adjacent long gaps, so no incident edge can be accepted before the pairs clear and no subsequent partner is within \(T\). Thus the union over integer cutoffs is the unique stable matching.

## 2. Index splitting gives the same transform equations

For specified endpoint colors \(i,j\), let \(F_{ij}(t,dx)\) be the **sum** over lengths of all blocks of \(m=1,2,\ldots\) consecutive original gaps, of the probability measure of their total length \(x\) with both endpoints surviving cutoff \(t\) and the interior cleared. For each \(m\) use \(m\) independent gaps, independent interior colors and the specified endpoint colors. Let \(G(t,dx)_{ij}=\sqrt{p_i p_j}F_{ij}(t,dx)\), and write \(G_s(t)\) for its Laplace transform. A bound on each entry is \(\sum_{m\ge1}\widehat\mu(s)^m\), so these transforms exist for \(s>0\). \(K_{ij}(du)\) is the same weighted block measure at its own length \(u\), with survival just before \(u\) instead of through a deterministic cutoff and with \(i\ne j\). In words it measures that the two endpoints would ultimately be matched to each other in the finite block. It is atomless and locally finite by the same bound. At cutoff zero, just one gap (no interior) contributes \(G_s(0)=\widehat\mu(s)vv^{\mathsf T}\), where \(v_i=\sqrt{p_i}\).

The barrier argument is purely deterministic: an accepted compatible edge cannot straddle a surviving point, because one endpoint could have paired with that point earlier; and gluing the separate interval results when all designated endpoints survive cannot add a crossing edge. Indeed if the nearest designated boundary on each side of a candidate is incompatible with its respective endpoint, the sequence of crossed boundaries contains consecutive distinct colors, which cannot both survive this longer candidate's cutoff. Hence the Poisson equations transfer by splitting at deterministic indices instead of inserting points. For precision, sum over the index \(m\) of a root's candidate partner. At its candidate length, the first \(m\) gaps and all remaining gaps are independent, with the common endpoint color fixed. This gives the half-line equation, and the two halves survive independently conditional on the root color:
\[
       dh(t)=-dK(t)\,h(t),\qquad h_i(0)=\sqrt{p_i},\qquad
       \mathbb P_i(X>t)=h_i(t)^2/p_i .
\]
For a finite block gain, the last interior matched pair partitions its sequence of iid gaps into three disjoint consecutive sequences of positive lengths. Conversely those three cleared sequences and \(K\) for the middle accepted edge give exactly that gain, with distinct lengths. Every such triple has one place in the sum over the full block length and the two interior endpoint indices. Loss occurs only at the compatible full-block endpoint match. Summing the nonnegative measures for gains and losses separately gives the Stieltjes equations
\[
 dG_s(t)=e^{-s t}\big(G_s(t)\,dK(t)\,G_s(t)-dK(t)\big),
 \qquad G_s(0)=\widehat\mu(s)vv^{\mathsf T}. \tag{4}
\]
All functions are continuous of locally bounded variation: positive gain and loss measures are bounded in cumulative mass by the geometric Laplace bounds above and compact-time bounds on \(K\), and every threshold loss or gain has atomless length. In particular there is no distinction between the two one-sided values in a Stieltjes integral. Norm \(<1\) for \(G_s(t)\), \(s>0\), follows by summing the first-survivor identity over the index of this survivor (the three deterministic-index pieces factor): \(G_0(t)h(t)=h(t)\), with \(h_i(t)>0\) by the protected-singleton events, and \(G_s(t)h(t)<h(t)\) componentwise. The conditional successor gap transform is \((G_s(t))_{ij}h_j(t)/h_i(t)\).

## 3. Solving, and Tauberian inversion

The continuous bounded-variation matrix chain rule in (4) gives, for \(U_s=(I-G_s)(I+G_s)^{-1}\),
\[
 dU_s=e^{-st}(dK\,U_s+U_s\,dK),\qquad
 U_s(0)=I-\frac{2\widehat\mu(s)}{1+\widehat\mu(s)}vv^{\mathsf T}.
\]
Indeed the rule follows from telescoping the first-order derivative along a partition; errors are bounded by maximum oscillation times total variation, which tends to zero. The terminal \(U_s(\infty)\) is diagonal, since compatible survivor gaps lie beyond \(t\), and their transforms are bounded by \(e^{-s t/2}\sum_{m\ge1}\widehat\mu(s/2)^m\); the same-color transforms are increasing and bounded. For two colors \(dK=J\,db\), so with \(A_s(t)=\int_{[0,t]}e^{-su}\,db(u)\) the solution is \(U_s(t)=e^{A_s(t)J}U_s(0)e^{A_s(t)J}\). The vanishing terminal off-diagonal gives \(\tanh(2A_s(\infty))=c\widehat\mu(s)\); uniqueness of Laplace transforms gives \(db=\tfrac12 Q_c\). With equal \(k\) colors \(dK=(\mathbf1\mathbf1^{\mathsf T}-I)\,db\), and the terminal matrix is scalar by symmetry. Equating its two eigenvalues gives \(A_s(\infty)=k^{-1}\operatorname{atanh}(\widehat\mu(s))\), hence \(db=k^{-1}Q_1\) and \(U_s(\infty)=L(s)I\). These are the stated distance formulas and (2). In the equal case the conditional gap joint transform over its colors converges to the asserted diagonal transform. Since this transform tends to one as \(s\downarrow0\), the limiting distribution is a proper law and the successor color converges as claimed.

Finally set \(Q=Q_1\), and suppose \(1-\widehat\mu(s)\sim s^\alpha\ell(1/s)\). Since \(\widehat Q(s)=\operatorname{atanh}(\widehat\mu(s))\), regular variation yields
\[
 \widehat Q(1/t)=\tfrac12\log(2t^\alpha/\ell(t))+o(1),\qquad
 \widehat Q(a/t)-\widehat Q(b/t)\ \longrightarrow\ (\alpha/2)\log(b/a)
 \quad(0<a<b).
\]
Let \(\nu_t(dx)=Q(t\,dx)\). The finite measures \((e^{-x}-e^{-2x})\nu_t(dx)\) converge weakly to \((\alpha/2)(e^{-x}-e^{-2x})\,dx/x\) by the displayed transform differences (including convergence of total mass). Thus on compact subintervals of \((0,\infty)\), \(\nu_t\) tends vaguely to \((\alpha/2)dx/x\). Moreover \(Q([y,2y])\) is uniformly bounded in \(y>0\): for large \(y\), use the difference at \(a=1,b=2\) with \(t=y\) and a positive lower bound of \(e^{-x}-e^{-2x}\) on \([1,2]\); for bounded \(y\), use local finiteness. Therefore the difference \(Q([0,t])-\widehat Q(1/t)=\int(\mathbf1_{\{x\le1\}}-e^{-x})\,\nu_t(dx)\) converges to \(\alpha\gamma/2\): dyadic annuli near zero and infinity bound the errors by the summable envelopes \(x\) and \(e^{-x}\), and the limiting measure has no atom at the sole interior jump 1. Here \(\int_0^\infty(\mathbf1_{\{x\le1\}}-e^{-x})dx/x=\gamma\), the usual exponential-integral identity. This proves the first equivalent in (3). For the second, \(1-\mathbb E e^{-sZ}\sim2^{1-1/k}s^{\alpha/k}\ell(1/s)^{1/k}\), so the ordinary [Karamata Laplace-tail theorem, Bingham–Goldie–Teugels Theorem 8.1.6](https://doi.org/10.1017/CBO9780511721434) applies because \(0<\alpha/k<1\). No regular variation assumption is needed for the exact formulas.
