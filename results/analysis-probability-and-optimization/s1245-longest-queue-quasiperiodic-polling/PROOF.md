# Quasiperiodic longest-queue polling in the stationary large-setup limit

Proposed proof, not externally refereed. At the end of §4, [Boon–Boxma–Winands (2011), author PDF p. 7](https://arxiv.org/pdf/1408.0142#page=7) ask which dynamic polling disciplines become deterministic in the large-setup limit; their symmetric longest-queue Table 3 observes disappearance of variability in a queue's scaled polling count. Here the same exhaustive longest-queue discipline on three stationary Poisson queues has a qualitatively different limit. For every prescribed irrational \(\alpha\in(0,1)\) and integer \(m\ge2\), two explicit fast rates and a tuned third rate yield a unique stationary fluid path law. Between consecutive visits to the third queue it makes either \(m\) or \(m+1\) fast pairs, with the choices coded by rotation by \(\alpha\). No periodic component survives and the scaled ordinary third-queue polling law is singular continuous, supported on a compact set of upper box dimension zero.

This concerns stable Poisson queues, common positive deterministic infrastructure times that grow, and the ordinary unweighted longest-queue rule. It complements the [periodic fluid companion](boon-boxma-winands-longest-queue-arbitrarily-many-atoms.md), and neither is a claim about numbered cyclic Conjecture 4.2 or a full classification of dynamic disciplines. Close antecedents are [MacPhee–Menshikov–Popov–Volkov (2006), §§2–3](https://doi.org/10.1214/105051606000000376), who construct aperiodic greedy-type exhaustive sequences in the transient zero-switchover regime, and [Fernandes–Pires (2020), §§1–2](https://arxiv.org/abs/1903.00806), who find a common Cantor attractor in a deterministic, critically loaded fixed-total-fluid model with destination scores depending on the current tank and without setups. The rotation coding itself is classical in piecewise contractions; see [Laurent–Nogueira (2018)](https://doi.org/10.3934/jmd.2018007). The points here are its realization by the ordinary longest-queue rule in a stable large-setup model, and the convergence of the actual stationary polling laws, not a new abstract rotation theorem.

## 1. Stationary fluid paths and a two-branch return

Use the [stationary model and fluid reduction](boon-boxma-winands-longest-queue-fluid-phase-mixture.md), with independent Poisson counts, common deterministic service duration \(b>0\), common setup duration \(S\), and the routing decision made just at an exhaustive completion, before the next setup. Write queue labels \(A,B,C\), arrival rates \(3/2,1,c\), and \(\beta_i=b\lambda_i,\ \rho=\sum_i\beta_i<1\). At fixed rates and \(b\) the stationary completion chains have uniform fourth moments after scaling the counts by \(S\). Every subsequential stationary fluid path has nonnegative ages \(a_i\), total scaled count bounded above by \(v_*=3\sum_i\lambda_i/(1-\rho)\), selects a maximizer of \(\lambda_i a_i\), and runs the fixed-label affine age updates with duration
\[
 f_i(a_i)=\frac{1+\beta_i a_i}{1-\beta_i}
\]
in units of \(S\). The chosen age resets to zero at completion; the others increase by that duration. These statements apply to the two-sided stationary path, with ties in the limit allowed to use either maximizer. The choices and durations can be retained as finite-block marks in the convergence, by the conditional busy-period laws of large numbers. Polling a queue means observing it after its setup and before service; its limiting scaled count is \(\lambda_i(1+a_i)\), with \(a_i\) the age before that setup.

Let \(c_0=1/(2m)\). Choose a fixed small interval \(I=[c_-,c_+]\) containing \(c_0\) in its interior, as follows. Start with \(I\subset[c_0/2,3c_0/2]\) and a fixed integer age cutoff \(L\) larger than the uniform bound \(v_*/\min_i\lambda_i\) there for all sufficiently small \(b\). Each queue has reset within \(L\) visits on any stationary fluid path, since every visit duration is at least 1. Integer ages \(n_i\) since each last reset differ from the corresponding \(a_i\) by \(O(b)L\) uniformly. For the finite age domain up to \(L\), shrink \(I\) and then \(b\) so that every strict pairwise score comparison at \(c=c_0,b=0\) persists for fluid ages and all \(c\in I\). This is possible by the strictly positive minimum of finitely many nonzero differences. Thus actual choices are among the maximizing integer choices at \(c_0\).

After any \(C\) the first two visits are to the two fast queues in one order, since \(C\)'s score is still below 1. Thereafter, until \(C\) is next chosen, the fast queues alternate and their positive integer score is 1 just after \(A\) and \(3/2\) just after \(B\). The next \(C\) comes just after \(A\): the first eligible age after \(A\) is \(2m\) (tie), \(2m+1\) or \(2m+2\), and no intervening decision just after \(B\) can select \(C\), since \((2m+1)c_0<3/2\). It follows that the post-\(C\) integer state is then \((1,2,0)\) and remains so at every return to \(C\); all stationary paths are synchronized in this sense, since bounded ages imply infinitely many \(C\)-visits in both directions. On this return section \(B,A\) are strictly selected in order to start, and the next return consists of \((BA)^j C\), \(j=m\) or \(m+1\). The only possible non-strict choice is after \(A_m\), between \(B\) and \(C\). At age \(2m+2\) the \(C\)-score strictly exceeds the \(B\)-score.

At a \(C\)-completion the two ages \((a_A,a_B)\) are \((z,z+x)\), where \(z\) was the \(C\)-visit duration and \(x\) the duration of the immediately preceding \(A\). Set
\[
 \gamma_i=\frac{\beta_i}{1-\beta_i},\quad
 r=\gamma_A\gamma_B,\quad
 \eta=\frac{\beta_A}{(1-\beta_A)(1-\beta_B)},\quad
 x_*=1+\frac{2\beta_A}{1-\beta_A-\beta_B},\quad
 y_*=1+\frac{2\beta_B}{1-\beta_A-\beta_B},\quad
 u=x-x_* .
\]
Here \(x_*,y_*\) are the durations under uninterrupted fast alternation. Write \(w=ru+\eta z\), \(U_j=1+r+\cdots+r^{j-1}\) with \(U_0=0\), and \(M_j=U_j+\gamma_B U_{j-1}\). Directly updating the ages gives
\[
 x_1=x_*+w,\quad x_j=x_*+r^{j-1}w,\quad
 y_1=y_*+\gamma_B(u+z),\quad
 y_{j+1}=y_*+\gamma_B r^{j-1}w .
\]
Indeed \(y_1=f_B(x+z), x_1=f_A(z+y_1)\), and thereafter \(y_{j+1}=f_B(x_j), x_{j+1}=f_A(y_{j+1})\). The age of \(C\) after \(j\) pairs is therefore
\[
 P_j=j(x_*+y_*)+\gamma_B(u+z)+M_j w.
\]
The return map for a fixed \(j\) is
\[
 G_j(u,z)=(r^{j-1}w,\ f_C(P_j)).
\tag{1}
\]
At the deciding comparison just after \(A_m\), the \(B\)-age is \(x_m\); \(C\) is visited at once if \(H_c>0\), and after one more pair if \(H_c<0\), where
\[
 H_c(u,z)=cP_m-x_*-r^{m-1}w.
\tag{2}
\]
At zero both branches are allowed. Below label the short branch \(m\) by 0 and the long branch \(m+1\) by 1.

## 2. Contraction, ordering and parameter tuning

Use \(J=[-1,1]\times[1/2,2]\). All stationary return states belong to \(J\) for small \(b\) by the uniform duration bound \(1+O(b)\); the two fixed-branch maps on the whole abstract rectangle map it strictly inside itself, since their values converge uniformly to \((0,1)\). These artificial maps will also be used on branch histories not satisfying the routing rule.

Here and below all \(O(\cdot)\) bounds are uniform over \(c\in I\) and \(J\), with \(m\) fixed. The gradient entries are in coordinate order \(u,z\). Equation (1), using \(\gamma_B=b+O(b^2)\), \(\eta=(3/2)b+O(b^2)\), \(r=O(b^2)\) and \(M_j=1+O(b)\), gives
\[
 \nabla G_j^u=O(b^{2m-1}),\qquad
 \nabla G_j^z=cb^2(1,5/2)+O(b^3),\qquad
 G_j^z=1+cb(1+2j)+O(b^2)
\tag{3}
\]
for \(j=m,m+1\). Similarly
\[
 \nabla H_c=cb(1,5/2)+O(b^2),\qquad H_c=2mc-1+O(b).
\tag{4}
\]
In particular the maps are uniformly contracting in sup norm with a common factor \(\kappa<1\). The order cone is
\[
 {\cal K}=\{(\Delta u,\Delta z):\Delta z\ge|\Delta u|\}.
\]
For any two states in \(J\), the long output minus the short output is in its strict interior: the \(z\)-difference is \(2cb+O(b^2)>0\) and the \(u\)-difference is \(O(b^{2m-1})\). Each branch sends nonzero cone differences strictly into that cone, because its \(z\)-difference is bounded below by a constant times \(b^2\Delta z\), while the \(u\)-difference is \(O(b^{2m-1}\Delta z)=o(b^2\Delta z)\). Equation (4) shows that \(H_c\) strictly increases along nonzero cone differences. These assertions all hold for every sufficiently small fixed \(b>0\), uniformly on \(I\).

Let \(K=\{0,1\}^{\mathbb N}\) be the space of past branch words, most recent symbol first, with lexicographic order. By uniform contraction, the infinite pullback
\[
 \Pi_c(\omega)=\lim_{k\to\infty}G_{m+\omega_1}\circ\cdots\circ
                   G_{m+\omega_k}(v),\qquad v\in J,
\]
exists, is independent of \(v\), and is continuous jointly in \(c,\omega\). Histories with the same first \(k\) symbols give states at distance at most \(\operatorname{diam}(J)\kappa^k\). At the first differing symbol the branch separation of (3) orders the outputs, and the shared outer composition preserves that strict order. Hence if \(\omega<\omega'\), then \(\Pi_c(\omega')-\Pi_c(\omega)\) belongs to the strict order cone, so in particular the \(z\)-coordinate and \(H_c\circ\Pi_c\) strictly increase. Every bounded two-sided return path equals this pullback evaluated at its successive pasts.

Fix an irrational \(\alpha\in(0,1)\). Put \(R\theta=\theta+\alpha\bmod1\), \(e(\theta)=\mathbf 1_{[1-\alpha,1)}(\theta)\), and let \(v(\theta)=(e(R^{-j}\theta))_{j\ge1}\). The threshold phase \(\theta_*=1-\alpha\) is not a cut point of *any* past coordinate: the cuts of the first \(k\) coordinates in circle order are contained in \(\{0,\alpha,\ldots,k\alpha\}\). Thus \(v\) is continuous into \(K\) at \(\theta_*\), and there is a unique past word \(\omega_*=v(\theta_*)\) at that phase. By (4) \(H_c(\Pi_c(\omega_*))\) is negative at \(c_-\), positive at \(c_+\), and continuous. Choose its zero \(c=c_\alpha\). This choice is unique within \(I\): \(P_m\) does not depend explicitly on \(c\), and \(P_m\ge m\) on \(J\) for small \(b\), so the direct increase of \(H_c\) is at least \(m(c'-c)\). The parameter dependence of \(G_j\) on the rectangle is uniformly \(O(b)|c'-c|\) (only \(f_C\) changes). Contraction therefore bounds the change of \(\Pi_c(\omega)\) by \(O(b)|c'-c|\); by (4) this contributes an error only \(O(b^2)|c'-c|\) to the comparison. It follows that the same monotonicity lower bound, say \(m/2\), holds for \(c\mapsto H_c(\Pi_c(\omega))\) for every word.

At this parameter the actual symbolic evolution is thus particularly simple. Prefix a 1 when \(\omega<\omega_*\), prefix a 0 when \(\omega>\omega_*\), and allow either at equality. This description is proved directly from (1)–(4); \(\alpha\) is not an input to the server, which still uses its sole longest-queue comparison.

## 3. The unique stationary law of the symbolic dynamics

The map \(\theta\mapsto v(\theta)\) is strictly decreasing in the lexicographic order for regular phases in \((0,1)\), meaning phases outside the countable orbit of 0. To see this, the first past symbol is 1 for \(0<\theta<\alpha\) and 0 for \(\alpha<\theta<1\). Within either interval, applying \(R^{-1}\) preserves order, so the same argument applies to the next symbol. Two distinct phases must eventually separate, because the cuts of the first \(k\) past symbols fill the dense family \(\{j\alpha\}\) as \(k\to\infty\). The latter also follows inductively by pulling back the two cuts of \(e\) and taking their union. Hence \(\theta>\theta_*\) means \(v(\theta)<\omega_*\), and the prefixing rule is exactly \(v(\theta)\mapsto v(R\theta)\) on regular phases.

Let \(W\) be the closure in \(K\) of these histories. At each phase one or two one-sided histories lie over it; equal histories cannot come from two distinct phases on the circle, by the dense cut argument. The two extremes of \(W\) are the limits at \(1^-\) (smallest) and \(0^+\) (largest), lying over the same circle phase. Every interior cut yields at most a split into its two one-sided limits. Thus there is a well-defined continuous phase projection \(\pi:W\to\mathbb R/\mathbb Z\), with one-to-one fibres except on a countable set. For example its graph is the compact closure of the regular phase/code graph; uniqueness of the phase for each code makes the projection continuous. Passing to one-sided limits shows that allowed updates on \(W\) remain in \(W\) and advance the phase by \(R\). In particular at \(\omega_*\) both prefixes occur as limits from its two sides, and advance to phase 0.

For completeness no other symbolic stationary classes can escape this set. First, a word below \(\min W\) acquires prefix 1 and thereby lies between the two extremes: the image of \(\min W\) has prefix 1 and lies in \(W\), whereas \(\min W\) has prefix 0. For a word above \(\max W\), use the analogous prefix 0. For any non-\(W\) word in the resulting order interval, bracket it by its closest lower and upper \(W\)-words, using compactness in the lex order (or its ternary Cantor embedding). No other \(W\)-word lies strictly between those endpoints. They therefore lie over the same phase, since otherwise a regular intermediate phase has a word strictly between them. Their common phase is a split past cut, of the form \(j\alpha\bmod1\) with \(j\ge1\); it is not \(\theta_*\). These endpoints and the word between them receive the same prefix, since the separating word \(\omega_*\) lies in \(W\) at a different phase. Their two images have the same new phase \((j+1)\alpha\bmod1\), again not \(\theta_*\). At each later step the same bracketing argument applies: over a split phase the two histories are adjacent in \(W\), and (if unequal) the images are the two histories over the next split phase. After \(n\) updates the endpoints and the iterated word have a shared first \(n\) symbols. Thus distance to \(W\) in the standard prefix metric tends to zero for every allowed path, irrespective of tie rules.

An invariant law for the prefix rule is now supported on \(W\), by stationarity and this attraction. Its phase projection is invariant under the irrational rotation, hence is Lebesgue probability: the nonconstant Fourier coefficients vanish. Since almost every phase has a unique history, this prescribes a unique marginal and a unique two-sided stationary path. At the threshold the stationary law has zero mass, so there is no stochastic ambiguity of the transitions. Conversely a uniform phase with two-sided rotation gives that law.

## 4. Returning to actual stationary polling laws

For any subsequential stationary fluid completion path, the event that the current visit just completed \(C\) has positive probability (the return gaps are bounded by \(2m+3\)). Conditioning on that event gives the stationary law for the return shift: in a two-sided shift-invariant process, the pieces classified by their first positive return times shift to the pieces classified by their last negative return times, partitioning the section. At the returns, stationary past-word histories apply by the bounded pullback above, and so their unique law is the uniform-phase law in §3. The conditional fluid age/duration paths from each return to the next are deterministic from this phase except on a null set. The unconditional completion law is reconstructed uniquely by the finite discrete suspension: place the observations from each return at offsets \(0,\ldots,2m+2 e(\theta)\), integrate their sum against uniform phase, and divide by the mean gap \(2m+1+2\alpha\). This identity partitions a two-sided trajectory by its last \(C\)-return. It is not uniform physical-time sampling. In particular every subsequential stationary limit is the same, proving convergence of the stationary finite-block laws. No periodic fluid orbit can carry an invariant component, since its \(C\)-return law would be periodic instead of projecting to irrational rotation. The same argument excludes eventually periodic itineraries of finite nonnegative deterministic fluid starts: deterministic drift puts such a path eventually in the compact regime used above, and on an eventually repeated return word the contractive compositions converge to a periodic orbit satisfying all *weak* comparison inequalities. Such an orbit would be a periodic invariant path even with the permitted tie choices.

At a \(C\)-return, the scaled polling count at the matching pre-service observation is
\[
  \lambda_C(1+a_C)=\frac{(1-\beta_C)(z-1)}{b},
\]
where \(a_C\) is the age before its setup, and \(z=f_C(a_C)\). These paired polling and completion observations are one-to-one by visit; their Palm laws do not length-bias within a physical time cycle. One can equivalently take the count at the completion just before routing to \(C\), add the setup arrivals, and use the uniform conditional Poisson law of large numbers. The positive limiting rate of \(C\)-visits and the uniform fourth-moment estimate also give convergence of the first two polling moments. The \(z\)-coordinate of \(\Pi_c\) is strictly ordered by the history, so under uniform phase this limiting count has no atoms. Each length-\(k\) history prefix represented in \(W\) comes from one of the at most \(k+1\) regular phase intervals, or a one-sided limit with the same prefix. Consequently the supporting \(z\)-set is covered by at most \(k+1\) intervals of length \(O(\kappa^k)\). This gives upper box dimension zero, hence the limiting law is singular continuous. The support is exactly this compact image of \(W\), because every cylinder represented in \(W\) contains the histories of a positive-length regular phase interval.

The set of tuned rates in this theorem is uncountable but has upper box dimension zero. Indeed the threshold word for irrational \(\alpha\) has \(j\)th symbol \(\lfloor(j+1)\alpha\rfloor-\lfloor j\alpha\rfloor\), by substituting \(\theta_*\) in the past code. Its length-\(k\) digit sum equals \(\lfloor(k+1)\alpha\rfloor\). Thus threshold words strictly increase lexicographically with the slope \(\alpha\), and the corresponding zeros \(c_\alpha\) strictly decrease by §2. There are \(O(k^2)\) possible length-\(k\) prefixes as \(\alpha\) varies, since they only change across rationals of denominator at most \(k+1\). Within any such prefix class the threshold function varies by \(O(\kappa^k)\), and its uniform increasing slope bound in \(c\) puts all the zeros in an interval of that length. This shows the asserted size of the constructed exceptional set; it is not a classification of all arrival-rate triples.
