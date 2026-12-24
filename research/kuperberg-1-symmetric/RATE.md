# Exact variational rate for the fixed-threshold polar inner product

Research draft. Proposed proof, pending independent review. Companion to [the moment and tail theorem](PROOF.md).

## 1. A dimension-free formula

Use the notation of the companion: \(K\subset\mathbb R^n\) is a convex body invariant under all signed permutations, and \(p_K(c),q_K(c)\) are the ordinary and cone probabilities for the independent uniform polar pair. In particular the following concerns [Kuperberg's two tail proposals after Conjecture 5.1](https://arxiv.org/pdf/math/0610904#page=10), in the 1-symmetric subclass discussed by [Klartag, p. 5](https://arxiv.org/pdf/1710.08084#page=5). It gives the **optimal exponential rate**, not a closed-form evaluation of the variational problem. Logs are natural.

For a bounded positive nondecreasing step function \(F\) with finitely many steps on \((0,1)\), define
\[
           C(F)=\log 2-\int_0^1\log\left(\int_t^1 F(s)\,ds\right)dt .
\]
Use two such functions \(F,G\) and a probability law \(\pi\) on \(\mathbb R^2\) given by a bounded histogram: a finite grid of bounded rectangles, with constant density on each rectangle and zero outside. If \((U,V)\sim\pi\), write \(f,g\) for the increasing quantiles of \(|U|,|V|\), and \(H(\pi)=-\int_{\mathbb R^2} w\log w\) for the differential entropy of the density \(w\) with \(0\log0=0\).

For \(0<c<1\), define
\[
 \Lambda(c)=\sup\{H(\pi)-C(F)-C(G)\},                              \tag{1}
\]
over the data just described, with the constraints
\[
     \mathbb E_\pi UV>c,\qquad
           \int_0^1 fF,\quad\int_0^1 gG,\quad
           \int_0^1 fg,\quad\int_0^1 FG\quad\text{all }<1.       \tag{2}
\]
Only rational data are needed: step endpoints and heights, rectangle endpoints and probability masses may all be rational. Indeed by strictness one can approximate each finite set of real data, keeping zero masses zero and equal heights equal. The two quantiles converge in \(L^2\) under such approximation (weak convergence and common bounded support), the finite histogram entropy is continuous, and the integrals for \(C\) converge by the fixed positive lower and upper bounds on the heights in each approximation, giving logarithmic bounds at 1. Thus (1) is a countable formula over finite arrays. It does not involve a limit of optimizations over convex bodies.

**Theorem.** Both limits exist and
\[
        \lim_n\frac1n\log \sup_K p_K(c)
         =\lim_n\frac1n\log \sup_K q_K(c)
         =\Lambda(c).                                           \tag{3}
\]
The rate is finite, nonpositive and continuous on \((0,1)\). Crucially, (1) does **not** impose any uniform bound on the support of its histograms or the size of a nonzero score in the arrays.

The proof finds an ordered weighted \(\ell_1\) ball containing any 1-symmetric body with only subexponential volume loss. We apply the approximation to each of two polar bodies. Large coordinates, even when extremely rare, will be recorded, not removed.

## 2. A weighted ball with controlled volume

Write \(A=\sqrt n\, K,\ B=\sqrt n\, K^\circ=n A^\circ\); then \(p_K(c)\) is the probability of \(x\cdot y\ge nc\) for independent uniform \(x\in A,\ y\in B\). Rescaling \(K\) and inversely rescaling \(K^\circ\), assume the maximum absolute first coordinate of \(K\) is one. By symmetry and convexity it contains every signed coordinate vector and is contained in the unit cube, so the same is true of \(K^\circ\). Thus both \(A,B\) are in \([-\sqrt n,\sqrt n]^n\). Denote the sorted coordinate magnitudes of \(x\) by \(x_i^\uparrow\), in increasing order.

For a nonnegative nondecreasing vector \(F=(F_1,\ldots,F_n)\) with \(F_n>0\), write
\[
     S_i=\sum_{j=i}^n F_j,\quad
     W_F=\{x:\ \textstyle\sum_i F_i x_i^\uparrow\le n\}.
\]
The same letter \(F\) will denote its step function on the \(n\) equal intervals of \((0,1)\). The definition of \(C\) also makes sense if some initial heights vanish. We have
\[
   \begin{split}
      C_n(F)&:=n^{-1}\log |W_F|
                  =\log 2-\frac1n\sum_{i=1}^n\log(S_i/n),\\
      0&\le C(F)-C_n(F)\le (1+\log n)/n.                          \tag{4}
   \end{split}
\]
Indeed in the increasing positive chamber, writing \(d_i=x_i-x_{i-1}\) with \(x_0=0\), the region is \(d_i\ge0,\ \sum_i S_i d_i\le n\), with Jacobian one. Multiply its volume by \(2^n n!\). The second bound follows by comparing left and right endpoint sums for the log integral up to the last interval, with telescoping error at most \(n^{-1}\log(S_1/S_n)\), and integrating the last interval exactly; \(S_1/S_n\le n\).

Choose an increasing positive vector \(m\) in \(A\) maximizing
\[
                 \sum_{i=1}^n\log d_i,\qquad
                 d_i=m_i-m_{i-1},\qquad m_0=0 .
\]
There are points with all \(d_i>0\) and the objective tends to minus infinity at a zero increment; hence a maximum exists with strict inequalities. Set
\[
          F_i=1/d_i-1/d_{i+1}\ (i<n),\qquad F_n=1/d_n.
\]
This gradient supports \(A\) at \(m\), since the initial part of the segment from \(m\) toward **any** point of \(A\) stays in the strict chamber. It is nonnegative and nondecreasing by testing the sign changes and transpositions of \(m\). Also \(\sum F_i m_i=n\), so \(F\in B\) and \(A\subset W_F\).

We claim, uniformly in the normalized bodies,
\[
                  0\le C_n(F)-n^{-1}\log |A|=o(1).              \tag{5}
\]
Let \(Q\) interpolate \(Q(i/n)=m_i\) linearly, including zero. Then \(Q'=n d_i\) on the \(i\)-th interval. All these slopes lie between \(n^{-1/2}\) and \(n^{3/2}\), since \(S_i=1/d_i\le n\sqrt n\) by \(F\in B\), and \(d_i\le\sqrt n\). The law of independent uniform signs times \(Q(U_i)\), for independent uniforms \(U_i\) on \((0,1)\) independent of the signs, has negative log density at that sample
\[
                \sum_{i=1}^n\log(2 Q'(U_i)).
\]
Its mean is \(n C_n(F)\) by (4). For \(n\ge2\), Hoeffding's inequality and the slope bounds show that the probability this sum is below its mean by more than \(n^{3/4}\log n\) is at most \(\exp(-\sqrt n/2)\).

With probability at least \(1/n\) the ordered uniforms satisfy \(U_{(i)}\le i/n\) for all \(i\). Indeed their counts on the \(n\) equal intervals have a cyclically invariant distribution. Subtract one from each count: the sum is zero, and some cyclic shift has every partial sum nonnegative (start at a minimum of the prefix sums). On the indicated event the sorted magnitudes are at most the \(m_i\), so the sampled point belongs to \(A\), by unconditionality, permutation invariance and convexity. For large \(n\) this happens together with the lower log-density-cost bound with probability at least \(1/(2n)\). Therefore
\[
               |A|\ \ge\ (2n)^{-1}
                           \exp(n C_n(F)-n^{3/4}\log n).
\]
This proves (5). Applying the same argument to \(B\) gives a nonnegative nondecreasing \(G\in A\), \(B\subset W_G\), with the analogous volume estimate. In particular
\[
                              \int_0^1 FG\le1 .                  \tag{6}
\]
Here and below, \(z\in A,\ w\in B\) implies \(\sum z_i^\uparrow w_i^\uparrow\le n\), by polarity and signed permutations.

## 3. Recording events without losing sparse large products

Fix \(0<d<c<1\). We prove
\[
                    \limsup_n n^{-1}\log\sup_K p_K(c)
                                    \le\Lambda(d).                \tag{7}
\]
Use the normalization and scores of §2. Set \(s=n^{-1/4},\ \tau=n^{-2}\). On the positive half-line use one interval from 0 to \(\tau\), then intervals between consecutive \(\tau(1+s)^j\), \(j\ge0\), stopping as soon as \(\sqrt n\) is covered. Reflect to the negative half-line. Ignore interval boundaries of volume zero. The number of signed intervals is \(O(n^{1/4}\log n)\). For a pair of vectors record the counts of the \(n\) coordinate pairs in all ordered rectangular bins. The number of possible count arrays has log at most \(O(n^{1/2}\log^3 n)=o(n)\).

For an array meeting the event in \(A\times B\), choose one such representative \(x,y\). Form the law \(\pi\) which puts mass count divided by \(n\), uniformly, on each bin. The volume in the entire ambient product of this array is at most \(\exp(nH(\pi))\): multiply the multinomial coefficient by the product of the corresponding bin areas with multiplicity, and bound the coefficient by the exponential of \(n\) times the discrete entropy of the frequencies.

Couple \((U,V)\sim\pi\) with a uniform index \(i\) by sampling uniformly from the bin containing \(x_i,y_i\). Then
\[
          |U-x_i|\le s|x_i|+\tau,\qquad
          |V-y_i|\le s|y_i|+\tau .
\]
Since \(n^{-1}\sum_i |x_i y_i|\le1\) and all magnitudes are \(\le\sqrt n\),
\[
    \mathbb E_\pi UV\ge c-\big(2s+s^2+2(1+s)\tau\sqrt n+\tau^2\big).
\]
Likewise \(f(t)\le(1+s)x_i^\uparrow+\tau\) and \(g(t)\le(1+s)y_i^\uparrow+\tau\) on the \(i\)-th rank interval, almost everywhere, by the same coordinate bounds and sorting. Hence
\[
  \int fF,\ \int gG\ \le 1+s+\tau\sqrt n,\qquad
  \int fg\le (1+s)^2+2(1+s)\tau\sqrt n+\tau^2 .
\]
Together with (6), dividing **all four** variables \(U,V,F,G\) by \(1+3s\) gives strict feasibility in (2) with threshold \(d\) for sufficiently large \(n\), except possibly for zero initial score heights. Add an arbitrarily small positive constant to each score if needed, preserving strictness. The cost \(C\) is continuous in this change: the original integrated tail is bounded below by a positive multiple of \(1-t\) for each such finite array, by monotonicity and the positive mean. Scaling lost exactly \(4\log(1+3s)\) from \(H-C(F)-C(G)\). Rational approximation as in §1 is available after the perturbation. We conclude that the original objective is at most \(\Lambda(d)+o(1)\), uniformly, since the auxiliary perturbations may be taken arbitrarily small for each array. Use (4)–(5) for both denominator volumes and sum over the subexponential number of arrays. This proves (7).

## 4. Realizing feasible data

Fix any strictly feasible data in (1)–(2). For each \(n\) take \(F_i^{(n)},G_i^{(n)}\) the averages of \(F,G\) on the \(n\) rank intervals. These are increasing in the weak sense. Their step functions converge in \(L^2\) to the given scores, and \(C_n(F^{(n)})\to C(F)\), likewise for \(G\), by (4) and dominated convergence using the positive minimum and finite maximum of each fixed score.

Let \(f_x\) be the quantile step function of the magnitudes of a vector \(x\). Choose a sufficiently small **fixed** \(\eta>0\) and put
\[
       T_n=\{x:\|f_x-f\|_2\le\eta\},\qquad
       S_n=\{y:\|f_y-g\|_2\le\eta\}.
\]
Then for large \(n\), any vector in \(T_n\cup\{G^{(n)}\}\) and any vector in \(S_n\cup\{F^{(n)}\}\) have sorted magnitude inner product less than \(n\). This is precisely the four strict inequalities in (2) with \(L^2\) perturbations, by Cauchy–Schwarz.

Take \(A\) to be the convex hull of all signed permutations of \(T_n\cup\{G^{(n)}\}\), and \(B=n A^\circ\). The hull is compact and has interior since the score vector is strictly positive and all its sign changes are taken. Rearrangement gives
\[
             T_n\subset A,\quad S_n\subset B,\quad
               A\subset W_{F^{(n)}},\quad B\subset W_{G^{(n)}}.
\]
Thus the normalized log product volume is at most \(C(F)+C(G)+o(1)\).

Take \(n\) independent pairs with law \(\pi\). With probability tending to one their columns \(x,y\) belong to \(T_n,S_n\) by the law of large numbers for the empirical marginal distributions and second moments (bounded support); the empirical quantiles thus converge in \(L^2\). Also \(x\cdot y\ge nc\) with probability tending to one by strictness. The normalized negative log density at the joint sample tends to \(H(\pi)\) by the law of large numbers on the finitely many positive-mass bins. Hence for each \(\varepsilon>0\) the event volume in \(A\times B\) is at least \((1-o(1))\exp(n(H(\pi)-\varepsilon))\). Choosing \(K=A/\sqrt n\), sending \(\varepsilon\) to zero and taking the supremum yields
\[
                  \liminf_n n^{-1}\log\sup_K p_K(c)
                                 \ge \Lambda(c).                 \tag{8}
\]
In particular \(\Lambda(c)\le0\); it is finite since an independent histogram concentrated in a small square near \((r,r)\) with \(\sqrt c<r<1\) and small constant scores gives feasible finite data.

## 5. Threshold continuity and cone sampling

For \(0<d<c<1\) put \(\lambda=\sqrt{(c-d)/(1-d)}\). For **each** symmetric body we have
\[
                       p_K(c)\ge(1-\lambda)^{2n}p_K(d).           \tag{9}
\]
For \(x\in K,\ y\in K^\circ\) with \(z=x\cdot y\ge d\), put \(a=\|x\|_K\) and choose \(y_*\in K^\circ\) with \(x\cdot y_*=a\). One can use \(\nabla\|x\|_K\) at differentiability points, discarding a null set of \(x\)'s. Set
\[
   x'=(1-\lambda)x+\lambda x/a,\qquad
   y'=(1-\lambda)y+\lambda y_*.
\]
Both stay in their bodies. Since \(a+z/a\ge2\sqrt z\ge 2z\), we have
\(x'\cdot y'\ge z+\lambda^2(1-z)\ge c\).
The map of \(x\) is injective: along each ray the gauge radius becomes \((1-\lambda)a+\lambda\). In polar coordinates it multiplies volume by at least \((1-\lambda)^n\), since the radial derivative is \(1-\lambda\) and the radius ratio at least \(1-\lambda\). For each fixed \(x\) the map of \(y\) is an affine contraction with volume factor \((1-\lambda)^n\). Integrating the corresponding slice-volume lower bounds proves (9).

Write \(P_n(c)=n^{-1}\log\sup_K p_K(c)\). Apply (9) to \(c<c'<1\) and then (7) at threshold \(c'\) with \(d=c\):
\[
     \limsup_n P_n(c)
        \le \Lambda(c)-2\log\left(1-\sqrt{(c'-c)/(1-c)}\right).
\]
Let \(c'\downarrow c\) and apply (8). Thus the ordinary limit is \(\Lambda(c)\); continuity on \((0,1)\) follows from monotonicity and (9).

Finally the two gauge radii are independent of the two cone directions under uniform product sampling, by radial integration. Each radius has distribution function \(r^n\) on \([0,1]\). For \(0<d<c\), restricting both radii to be at least \(\sqrt{d/c}\) gives
\[
        p_K(c)\le q_K(c)\le p_K(d)/(1-(d/c)^{n/2})^2.
\]
Taking normalized logs, optimizing, and letting \(d\uparrow c\) proves the cone assertion of (3).
