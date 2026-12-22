# Exact almost-sure limsup of the random-walk concave-majorant face count

Let \(X_i\) be iid atomless increments, of positive finite variance or in the domain of attraction of a nondegenerate \(\alpha\)-stable law with \(1<\alpha<2\). Center by the increment mean; this is an affine shear of every graph hull. Let \(S_n\) be the centered sum and \(\rho=\lim_n\Pr(S_n>0)\in(0,1)\). Write \(F_n^+\) for the upper concave-majorant face count on \([0,n]\) and \(F_n^-\) for the corresponding count of the negated walk. For \(r>0\) let \(u_r>r\) be the unique root
\[
  I_r(u_r)=1,\qquad I_r(u)=u\log(u/r)-u+r.
\]
Then, almost surely,
\[
 \limsup_{n\to\infty}\frac{F_n^+}{\log n}=\rho+u_{1-\rho},
 \qquad
 \limsup_{n\to\infty}\frac{F_n^-}{\log n}=1-\rho+u_\rho.                \tag{1}
\]
Together with the [exact liminf companion](qiao-steele-concave-majorant-sharp-almost-sure-liminf.md), the respective cluster sets are the closed intervals with lower endpoints \(\rho\) and \(1-\rho\) and upper endpoints (1). In particular the symmetric/finite-variance endpoint is \(1/2+u_{1/2}\), not the earlier one-band limsup lower bound, even for exponential or Gaussian increments.

[Qiao–Steele (2005), §4](https://citeseerx.ist.psu.edu/document?doi=dacfa4202b1155e5a87765474db08234652af7e1&repid=rep1&type=pdf#page=5) ask about light-tailed behavior and give the classical lower bound \(1\) for the normalized limsup; their heavy-tailed counterexample does not give (1). [Abramson–Pitman (2011), Theorems 1 and 9](https://arxiv.org/pdf/1011.3262) give the fixed-horizon cycle representations and the half-line marked Poisson process used here. The exact liminf companion already proves the upper bound in (1). The new step is a many-band lower bound in which an earlier event is tested on its archived window and only sufficiently high slope bands of a later event are charged to the fresh increments. No pair independence of overlapping entire walks is asserted.

## 1. Slope intensity and rare conditioning

We prove the upper-hull result. Use the reversed-increment walk, with law \(-X_i\), throughout the construction (positive slopes of the reflected graph are negative slopes of the original upper hull). Set \(r=1-\rho\). Write \(a(t)\) for its regularly varying norming of index \(\lambda=1/2\) or \(1/\alpha\), and \(b(t)\) for a decreasing equivalent of \(a(t)/t\), of index \(-\gamma=-(1-\lambda)\). As in the liminf companion, the fixed-horizon interval concentration is \(\Pr(S_\ell\in[z,z+h])\le C(1+h)/a(\ell)\) uniformly in \(z\), and there is \(q>1\) with
\[
   \mathbf E\max_{j\le n}|S_j|^q\le C a(n)^q. 
\]
Here and below sums denoted \(S_j\) in estimates for the reflected walk are computed from its \(-X\) increments. These are the standard concentration and maximal bounds in the stated domains of attraction; the finite-variance maximal bound takes \(q=2\), and the stable one any \(1<q<\alpha\). For stable attraction the latter also follows by truncation at \(a(n)x\): for large \(x\), the union of large increments and the centered truncated variance give a maximal tail \(O(x^{-\alpha+\varepsilon})\) by regular variation and Doob, with the bias of the truncated sum \(O(a(n)x^{1-\alpha+\varepsilon})\). Integrate at \(q<\alpha-\varepsilon\).

For the half-line upper hull the (length, increment) atoms are Poisson with intensity
\[
 \mu(\{\ell\},dy)=\ell^{-1}\Pr(S_\ell\in dy)\mathbf1_{y>0}.
\]
Thus for its slope \(y/\ell\) the mean count above \(b(T)\) is \((r+o(1))\log T\). To see this, below \(\ell=T\) use the interval bound to delete slopes between 0 and \(b(T)\) at cost \(O(1)\), since \(b(T)\sum_{\ell\le T}1/a(\ell)=O(1)\) and \(\sum1/(\ell a(\ell))<\infty\). Above \(T\), use \(q\)-moments and Potter with \(\gamma>0\) to bound the intensity by \(O(1)\). The mean count above any fixed positive threshold is finite by the same moment bound.

We need a little more from the marks. There exists \(0<\xi<1\), independent of \(T\), such that for any \(s\asymp b(T)\) with fixed comparison constants,
\[
 \int_{y/\ell\ge s}\ell^\xi\,d\mu\le C T^\xi,\qquad
 \int_{y/\ell\ge s}y^\xi\,d\mu\le C a(T)^\xi.                       \tag{2}
\]
For \(\ell\le T\) these follow by summing \(\ell^{\xi-1}\), respectively \(a(\ell)^\xi/\ell\). For \(\ell>T\), bound the probabilities by \(Ca(\ell)^q/(s\ell)^q\), and the truncated \(\xi\)-moments by \(Ca(\ell)^q/(s\ell)^{q-\xi}\). Potter and \(0<\xi<q\gamma\) with room to spare make the resulting power sums finite with the displayed scales.

Fix \(u>r\) with \(I=I_r(u)<1\), a number \(\theta\in(0,1)\), and a finite mesh \(d_0=\theta/J\) with \(J\ge1\). For large dyadic \(N\) let \(T_i=N^{i d_0}\), \(s_i=b(T_i)\), \(s_0=1\). For every \(1\le i\le J\) require the count in the disjoint band \([s_i,s_{i-1})\) to be exactly \(k_N=\lceil u d_0\log N\rceil\). Each band's mean is \(m_i=(r d_0+o(1))\log N\). By independent Poisson bands and Stirling, the half-line event of these counts has probability
\[
   p_\infty=N^{-I\theta+o(1)}.                                    \tag{3}
\]
Conditional on the exact band counts, the point locations in each band are iid with their normalized intensity, and the remaining slope process is unchanged. For any nonnegative mark function the conditional expected sum is at most a fixed multiple of its unconditional value: within band \(i\) the multiplier is \(k_N/m_i=O(1)\). In particular (2) holds up to constants under the conditioning, even for thresholds cutting through bands.

For later uses, at a fixed finite horizon \(k\) the count \(C_D\) in any union of these bands satisfies \(\mathbf E(C_D)_j\le m_D^j\), with \(m_D=\mu(D)\) the half-line intensity of that slope union. Indeed, expand the ordered marked-cycle choices in the fixed-size uniform permutation, with the factors \(1/\ell\) for each length and with distinct cycle sums using disjoint increments. Dropping the constraint that the total chosen length is at most \(k\) gives the bound. Applying the exponential moment bound \(\mathbf E e^{v C_D}\le\exp[m_D(e^v-1)]\) at \(v=\log(u/r)\) gives, uniformly for finite \(k\) and \(0\le i\le J\),
\[
 \Pr\bigl\{C_{[s_i,1)}\ge i k_N\bigr\}\le
                  N^{-I i d_0+o(1)}                             \tag{4}
\]
for \(i\ge1\); take the bound 1 for \(i=0\). The error in (4) depends only on the fixed finite number of bands, not the horizon.

## 2. Localized rare events and the near-pair bound

Choose \(\eta>0\) and then the mesh fine enough that
\[
   \theta+\eta<1,\qquad I d_0+\eta<1-\theta,
\]
and take \(L_i=\lceil N^{i d_0+\eta}\rceil\), \(L=L_J\), \(\nu=s_J\). At each original horizon \(n\in[N,2N]\), consider its backward graph \(R_n(v)=S_{n-v}-S_n\) on \(0\le v\le L\), using the original centered sums here. Define the archived-window event \(B_n\) to require:
* the \(J\) exact counts from §1 on that reversed graph;
* for every \(i\), all maximizing points for \(R_n(v)-sv\), for all \(s\ge s_i\), lie at \(v\le L_i\);
* \(R_n(L)\le(3/4)\nu L\).

The second condition can equivalently be tested by the endpoint of the last upper face of slope at least \(s_i\), or zero if none. Deterministic slope threshold ties are null; all statements may be made on the full-probability event with none of the countably many relevant ties. These conditions are functions only of the last \(L\) increments. Denote their common probability by \(p_N\). By (4), \(p_N\le N^{-I\theta+o(1)}\).

For the reverse inequality extend the segment by iid increments to a half-line. Under the conditioning of (3), the total time \(H_i\) of the half-line faces of slope at least \(s_i\) has \(\mathbf E H_i^\xi\le C T_i^\xi\) by (2), since \((\sum x)^\xi\le\sum x^\xi\). These faces form the initial part of the upper hull. The probability under the conditioning that some \(H_i>L_i\) is \(O(N^{-\eta\xi})\). For the slightly lower threshold \(\nu/2\), the total time and the total positive height of the faces above it are at most \(L\) and \(\nu L/4\), respectively, except with conditional probability \(O(N^{-\eta\xi})\), again by (2). The upper hull beyond these faces has slopes at most \(\nu/2\), whence the reversed position at time \(L\) is at most \(\nu L/4+(\nu/2)L\). If the high-face endpoints are before the prescribed cutoffs, the corresponding support values and maximizers do not change on truncating to \(L\). Thus the conditioned half-line event yields \(B_n\) with conditional probability \(1-O(N^{-\eta\xi})\), proving
\[
                         p_N=N^{-I\theta+o(1)}.                   \tag{5}
\]

Now let \(k=m-n>0\). For \(k\ge L\), \(B_n,B_m\) are independent. If \(k<L\), let \(i(k)\) be the largest \(i\) with \(L_i\le k\), or 0 if no such \(i\) exists. The event \(B_m\) forces the first \(i(k)\) high-band counts to be unchanged in the first \(k\) steps of its reversed graph. This is a deterministic restriction: all supporting maximizers of those slopes are already in the first \(k\) steps. These fresh steps are exactly increments after \(n\) and are independent of \(B_n\). Discard every other condition of \(B_m\) and apply (4) to that finite fresh suffix. The resulting bound is
\[
                    \Pr(B_n\cap B_m)\le p_N N^{-I d_0 i(k)+o(1)}. \tag{6}
\]
No relative approximation error for near pairs and no conditioning on unknown low slopes are used.

Let \(Z_N=\sum_{N\le n\le2N}\mathbf1_{B_n}\). For each \(0\le i<J\) the number of \(1\le k<L\) with \(i(k)=i\) is \(O(N^{(i+1)d_0+\eta})\). Since \(I<1\), (5)–(6) give
\[
 \frac{\operatorname{Var}Z_N}{(\mathbf E Z_N)^2}
 \le N^{-1+I\theta+o(1)}
       +N^{-(1-\theta)+I d_0+\eta+o(1)}.                         \tag{7}
\]
Both powers are strictly negative. Chebyshev and Borel–Cantelli on dyadic blocks give \(Z_N\ge\mathbf E Z_N/2\) eventually almost surely.

## 3. Transfer to actual horizons

The first \(L\) reversed increments that decide \(B_n\) are independent of the older original increments. On \(B_n\), if an older point at reversed time \(L+j\) has \(R_n(L+j)\ge \nu(L+j)\), its increment since \(L\) is at least \(\nu j+\nu L/4\). Conditional on the archived window the probability of such a crossing, even if the older increments are extended without time limit, is at most
\[
  C\left(\frac{a(L)}{\nu L}\right)^q
       \le C N^{-c\eta}.
\]
For the first bound treat \(j\le L\) by the maximal moment bound, and then use it on each dyadic block \(2^h L<j\le2^{h+1}L\) with height threshold \(c\,2^h\nu L\); Potter and \(\gamma>0\) sum the series. Without a crossing, every older point is strictly below the line of slope \(\nu\) through time zero. It cannot change any supporting maximum at slopes at least \(\nu\), so all \(J\) counts persist to the full length \(n\).

The expected number of archival successes spoiled this way is at most \(\mathbf E Z_N\cdot C N^{-c\eta}\). Markov's inequality at \(\mathbf E Z_N/4\) and Borel–Cantelli, together with (7), show that eventually every dyadic block contains a horizon with \(J k_N=(u\theta+o(1))\log N\) actual negative upper slopes in the prescribed bands. The all-horizon positive count is \((\rho+o(1))\log n\) almost surely by the liminf companion. At the successful horizons \(\log n/\log N\to1\), so the limsup is at least \(\rho+u\theta\). Take a deterministic countable family with \(\theta\uparrow1\) and \(u\uparrow u_r\), choosing \(J,\eta\) separately for each pair. The companion's upper bound proves equality. Negating the increments proves the other formula in (1).
