# Asymmetric stable Poisson matching on the line is never perfect

Research proof, 19 December 2026.

Take independent Poisson processes of positive red and blue intensities \(r_0,b_0\) on the real line. A pair is admissible if at least one endpoint is red. Among admissible partners each point prefers the closest, and being unmatched is worse than any admissible partner. Then the almost surely unique stable matching has **positive intensity of unmatched blue points for every intensity ratio**. In the normalization \(r_0+b_0=1\), if
\[
 L=\sqrt{r_0/b_0},\qquad \delta=\left(\frac{\sqrt{L^2+4}-L}{2}\right)^2,
 \tag{1}
\]
the unmatched blue intensity is at least \(b_0^{\,1+1/\delta}\). The bound is not claimed to be sharp.

This answers the real-line case of [Holroyd–Martin–Peres, Open Problem (i), first posed in 2017, published in AIHP 56 (2020), 826–846](https://arxiv.org/pdf/1708.04519#page=27), and equivalently the one-dimensional [Deijfen–Holroyd–Martin *fussy friendly frogs* question, §3.3, Amer. Math. Monthly 124 (2017), 387–402](https://ora.ox.ac.uk/objects/uuid:a53f7432-882f-48b7-87ae-74bacbed16a6/files/m241cea2f0e9f1c4106530fa99b72715b#page=12): the first player wins almost surely for every positive intensity ratio on the line. In that game the restricted color is called red, whereas here it is called blue. The former paper proves the corresponding nonperfectness for each fixed ratio in sufficiently high dimension and for a dyadic ultrametric; neither scope is the Euclidean line. No claim is made about the other fixed dimensions or monotonicity in the ratio. At the proof-method level, survival-based separation for unmarked stochastic one-dimensional interval coalescence is established in [Faggionato–Roberto–Toninelli, Ann. Appl. Probab. 24 (2014), §2.2, Lemma 2.5 and preceding discussion](https://arxiv.org/pdf/1112.4630#page=7). The argument here uses finite-interval probabilities with two endpoint colors, a last-pair identity, and a comparison between those colors.

## 1. Cutoff and separation at a surviving point

By dilation assume \(r_0+b_0=1\), and write \(\lambda_R=r_0,\lambda_B=b_0\). At cutoff \(t\), consider only admissible edges of lengths strictly less than \(t\), in increasing order of length, accepting an edge precisely when both endpoints are still free. Call a point surviving if it is free at cutoff \(t\). Even on the whole line this procedure at each finite cutoff is well-defined: the original Poisson spacings greater than \(t\) split the line into finite independent runs for the computation, and no considered edge can cross such a gap. The half-line with a specified extra endpoint at zero has the same property. Larger cutoffs leave all earlier decisions unchanged. Their union is a stable matching, since every admissible pair was tested at its own length and can only be rejected if one endpoint was matched at a smaller length. Uniqueness is also the usual ascending-edge characterization ([Holroyd–Martin–Peres, Proposition 2.1 and §7](https://arxiv.org/pdf/1708.04519#page=7)); alternatively, stability forces the first available compatible pair on each finite cutoff component, then inductively the rest of the accepted edges. Ties among point-pair lengths have probability zero, except for artificial deterministic endpoint coincidences in integral formulas that are null in the position variables.

A point that survives to \(t\) cannot be strictly between the endpoints of an accepted edge at cutoff \(t\). Indeed, such an edge has a red endpoint; that endpoint could have matched to the intermediate survivor at a strictly smaller length when both were still free. This gives the following exact cutting rule. Split the line, a half-line or a bounded interval at specified points and include each cut point as an endpoint in both adjoining pieces. If the cut points survive all local computations, the local outputs concatenate to the full output through cutoff \(t\). To check this by induction in increasing lengths, a first discrepancy would have to be a newly accepted edge crossing a cut point. Join its red endpoint to the first cut point between the two endpoints, on the red endpoint's side. This shorter, admissible edge is wholly in one piece and could not have been skipped there, since its endpoints are still free at the alleged discrepancy. Conversely, if all cut points survive the full computation, no crossing edge was accepted; the restrictions are the local computations by the same ordered-edge rule. This argument takes place in finite cutoff components, or finite pieces after adding the cut points.

Let \(p_i(t)\) be the probability that a fixed point of color \(i\) at zero survives the right half-line experiment. For every finite \(t\) it is positive by the event of no points in \((0,t)\). The cutting rule and independent half-lines imply that the probability a Palm point of color \(i\) survives on the whole line is \(p_i(t)^2\).

## 2. A two-by-two matrix from the next survivor

For \(x>0\), let \(u_{ij}(x,t)\) be the probability, in the finite interval \([0,x]\) with an independent Poisson interior and fixed endpoint colors \(i,j\), that both endpoints survive cutoff \(t\) and every interior point is already matched. By reflection it is symmetric in the endpoint colors. Define
\[
 K_{ij}(t)=\sqrt{\lambda_i\lambda_j}\int_0^\infty u_{ij}(x,t)\,dx,
 \qquad
 w_i(t)=\sqrt{\lambda_i}\,p_i(t).
 \tag{2}
\]
Then \(K(t)w(t)=w(t)\). Indeed, consider the right half-line experiment on the event that the specified root of color \(i\) is free at \(t\). There is a first surviving point to its right almost surely: isolated points with no neighbors at distance less than \(t\) exist arbitrarily far right, by disjoint bounded Poisson boxes and independence. For a point at \(x\) of color \(j\) to be that first survivor, the finite interval must realize \(u_{ij}(x,t)\), and independently the right half-line beyond \(x\), including the point at \(x\), must realize the survival event with probability \(p_j(t)\). Necessity and sufficiency are the cutting rule. Counting this first survivor by the Poisson one-point formula yields
\[
 p_i(t)=\sum_j\lambda_j\int_0^\infty u_{ij}(x,t)p_j(t)\,dx.
\]
It also proves that the integrals in (2) are finite at finite \(t\).

Write
\[
 K=\begin{pmatrix}a&b\\ b&c\end{pmatrix},\qquad s=w_R/w_B .
\]
The two rows of the identity yield
\[
 b=s(1-a),\qquad 1-c=bs,\qquad b^2=(1-a)(1-c).
 \tag{3}
\]
In particular \(a,c\le1\). There is a useful uniform improvement for \(a\). On the finite-interval event defining \(u_{RR}\), changing the right endpoint from red to blue removes only permissible edges incident to it, and every such removed edge was unused. Thus the greedy matching and the event are unchanged, so \(u_{RR}\le u_{RB}\) pointwise. It follows that
\[
 a\le Lb\le L\sqrt{1-a}.
\]
Solving this inequality gives \(1-a\ge\delta>0\), uniformly in \(t\), with (1).

## 3. Two exact time identities

Put \(C_{ij}(t)=\sqrt{\lambda_i\lambda_j}\,u_{ij}(t,t)\) for admissible pairs, and \(C_{BB}(t)=0\). The repeated argument \(t,t\) means separation of the two endpoints by exactly \(t\), tested using the strictly shorter edges. First, the partner time of a blue root on the half-line gives
\[
        -w_B'(t)=C_{BR}(t)w_R(t)
 \quad\text{for almost every }t.
 \tag{4}
\]
To see this, integrate over a proposed red partner at \(x=t\) by the one-point formula. Just before length \(t\) both designated points must be free, and there cannot be a third free point between them because it would have formed a shorter admissible edge with the red endpoint. The two free endpoints with all interior matched are exactly the event \(u_{BR}(t,t)\); on the right of the red point, independently, it must survive cutoff \(t\) with probability \(p_R(t)\). Conversely, these two events concatenate by the cutting rule and force acceptance of the edge of length \(t\). Hence \(1-p_B(t)=\lambda_R\int_0^t u_{BR}(h,h)p_R(h)\,dh\), proving (4) and local absolute continuity.

Second, for two blue boundary points, the event defining \(u_{BB}(x,t)\) persists after it occurs, since there are no remaining interior points and the two boundary points are incompatible. If a realization of it has any interior points, there is a unique last matched interior pair. Let its two colors be \(i,j\) and its distance \(h<t\). Mark its positions \(y,y+h\), and put \(z=x-y-h\). Immediately before length \(h\) the only survivors in \([0,x]\) are the two boundaries and these two interior points. The three consecutive intervals, of lengths \(y,h,z\), therefore realize the corresponding \(u_{Bi}(y,h),u_{ij}(h,h),u_{jB}(z,h)\). Conversely, if these three events occur and the central colors are compatible, the cutting rule gives precisely those four survivors before \(h\), the central edge matches at length \(h\), and the boundaries remain unmatched. Ties with a flank at length \(h\) are a null set. This uses the strict cutoff throughout; in particular a flank shorter than \(h\) with compatible endpoints cannot pass its interval test.

Counting that last interior pair by the Poisson two-point formula, integrating in \(x\), and changing variables to the three nonnegative lengths \((y,h,z)\) gives the identity
\[
 c(t)=b_0+\int_0^t\sum_{i,j}K_{Bi}(h) C_{ij}(h)K_{jB}(h)\,dh .
 \tag{5}
\]
Indeed the no-interior term contributes \(b_0\int_0^\infty e^{-x}\,dx=b_0\); the remaining prefactor is \(b_0\lambda_i\lambda_j\) on ordered left and right sites, exactly the product of the three square-root factors. The interiors of the three intervals are independent under the two-point formula. Each realized event is counted once, at its last pair. In particular \(c\) is locally absolutely continuous and
\[
 c'(t)=b(t)^2C_{RR}(t)+2 b(t)c(t)C_{BR}(t).
 \tag{6}
\]
Neither identity supposes an independent Poisson distribution of the surviving points.

## 4. A finite cumulative blue hazard

By (3), (4) and (6),
\[
 \frac{c'(t)}{c(t)}
    \ \ge\ 2(1-a(t))s(t)C_{BR}(t)
    \ \ge\ 2\delta\left(-\frac{d}{dt}\log w_B(t)\right).
\]
Since \(b_0\le c(t)\le1\), integration gives \(p_B(t)\ge b_0^{1/(2\delta)}\), for every finite \(t\). The limiting half-line survival probability is therefore positive. Squaring for the independent half-lines and multiplying by \(b_0\) gives the claimed Palm intensity bound. The Poisson matching is a translation-equivariant function of the two processes, so ergodicity gives that positive asymptotic density almost surely, in particular infinitely many unmatched points. Dilation gives the general intensities. \(\square\)
