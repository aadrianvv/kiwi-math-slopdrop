# Finite second moments suffice for the SBP stationary BAR limit

Research draft. [Braverman, Dai and Miyazawa (BDM), *The BAR Approach for Multiclass Queueing Networks with SBP Service Policies*, §5 immediately after Theorem 5.1](https://arxiv.org/pdf/2302.05791#page=33) ask whether Assumption 5.1b suffices. See also the [published article](https://doi.org/10.1287/stsy.2023.0011). We prove that it does, keeping the remaining hypotheses, including the uniform-integrability and matrix assumptions. We do **not** infer them from the offered loads.

The argument uses stationary increments over a short **diffusion-time** interval, first passing to the heavy-traffic limit and only then shrinking the interval. The primitive errors are asymptotically Brownian, but we need neither a prelimit diffusion martingale nor a unique deterministic reflecting map. A regulator estimate controls the error in replacing its entire contribution by a boundary integral. Long interruptions of a residual service are handled by counting only the effort actually applied to it.

## 1. Statement and notation

Use the setting and numbering of BDM §§3–5. There are $K$ classes and $d$ single-server stations with fixed static buffer priorities (SBP), non-idling and preemptive-resume. Each class belongs to one station. Write $C_{ik}=\mathbf1_{\{s(k)=i\}}$. For each station $i$ denote its lowest class by $\ell_i$, write $L=(\ell_i)_{1\le i\le d}$ in station order and let $H$ be the other classes. External renewal streams, service sequences and routing choices are independent primitive sequences, i.i.d. within each sequence. A class-$k$ completion routes by a vector $\Phi_k$ taking values $0,e_1,\ldots,e_K$, with mean the transpose of row $k$ of a fixed substochastic matrix $P$ of spectral radius less than one. The state includes counts $Z$, residual interarrivals and current or next class residual services as in BDM (3.14), and does not anticipate fresh primitives.

**Theorem.** BDM Theorem 5.1 holds with Assumption 5.1 replaced by Assumption 5.1b. More explicitly, the interarrival and service laws are fixed unit-mean laws times their respective means, with finite second moments. Keep Assumptions 5.2–5.5 and positive definiteness of the reduced quadratic form. Then
$$
                        (rZ_L^{(r)},rZ_H^{(r)})\Rightarrow (X^*,0)
$$
in stationarity as $r\downarrow0$, where $X^*$ has the stationary reflecting Brownian law of BDM (4.2), (5.19)–(5.21).

Here are the hypotheses and parameters used below. External rates and service means have BDM's affine dependence on $r$ with limits $\lambda,m$, where $m>0$. Write
$$
 M_r=\operatorname{diag}(m_r),\qquad
 \alpha_r=(I-P^\top)^{-1}\lambda_r,\qquad
 \rho_r=C M_r\alpha_r,\qquad
 b_r=(\mathbf1-\rho_r)/r\ \to\ b>0 .
$$
We work for small $r$, so all stations are subcritical. An absent external stream contributes zero. We assume a unique stationary law for each system and uniform integrability of the stationary $Z_k^{(r)}$ for each $k\in H$, exactly BDM (5.12).

Define
$$
 Q_r=C M_r(I-P^\top)^{-1},\qquad R_r=(Q_{\cdot L,r})^{-1}.
$$
No subscript $r$ on a deterministic matrix means its limit. To see that the inverse exists, BDM use $A=(I-P^\top)M^{-1}(I-B)$ with $B$ pointing to the immediately higher priority on the same station. The rows indexed by $L$ of $(I-B)^{-1}$ are $C$, so the $L$ rows of $A^{-1}$ equal $Q$. By invertibility of $A_{HH}$ in Assumption 5.5, $Q_{\cdot L}$ is invertible, with inverse the Schur complement $R$ in (5.18). Thus $R_r$ exists for small $r$ and tends to $R$. By the rest of 5.5, $R$ is completely $\mathcal S$ and $(R,b)$ is tight in Definition 4.2.

## 2. Renewal errors at stationarity

In a stationary system abbreviate cumulative external arrivals by $A^e$, completions by $D$, and service efforts by $T$, all measured from time zero. We reserve $I(t)$ for cumulative station idle times. Use the centered errors
$$
 E^e(t)=A^e(t)-\lambda_r t,\qquad
 E^s(t)=D(t)-M_r^{-1}T(t),\qquad
 E^p(t)=\sum_k\sum_{n=1}^{D_k(t)}(\Phi_{k,n}-\mathbb E\Phi_k).
$$
For a cumulative process or population $Y$, let $\widehat Y(t)=rY(t/r^2)$; all process estimates are on a fixed $[0,h]$ unless otherwise noted.

We give details ensuring that only second moments are used. Measure each renewal clock in **unitized effort**: its speed in calendar time is its external rate for arrivals or its service rate times the indicator of actual service for a class. These speeds are bounded above uniformly, even if a limiting external rate is zero. Denote speed by $a(t)$, current residual in these units by $U(t)$, and the fresh mean-one requirement by $S$. The primitive is refreshed at each completion of its clock, including when the next job has to wait to start service.

For any deterministic interval of length $J\ge1$, the renewal count $N$ of one such clock satisfies
$$
                 \Pr(N>n)\le C e^{-c n}\qquad(n\ge C J).        \tag{1}
$$
Indeed after the first event at most a constant times $J$ effort is available for fresh renewals, so use a fixed negative exponential tilt on the fresh sum, with $\mathbb E e^{-S}<1$. The same argument applies conditional on the state at the left endpoint. There are only finitely many laws. In particular the stationary intensities are finite. The arrival intensities are $\lambda_r$ by renewal theory, or by the strong law and (1). Completion intensities are $\alpha_r$: take expectations of the count balances, using independence of the next routing choice from the occurrence of its completion. Even if the stationary counts have infinite mean, the difference of their truncations is dominated by the integrable number of events between endpoints, so its expectation tends to that of the true difference, which is zero. This gives the traffic equations.

For each clock let $\nu$ denote its stationary renewal intensity. We have
$$
       \mathbb E[a(0)U(0)\mathbf1_{\{U(0)>x\}}]
                  \le \nu\,\mathbb E[S^2\mathbf1_{\{S>x\}}].    \tag{2}
$$
Cap $U$ in the integrand by $M'$ and time-average over $[0,J]$. The initial residual contributes at most $M'\min(U(0),C J)$ to the integral, negligible in expectation after division by $J$ as $J\to\infty$ since $U(0)<\infty$ a.s. Each later requirement contributes at most $S^2\mathbf1_{\{S>x\}}$ in its own effort time, and the event that the renewal drawing this new requirement occurs by $J$ is independent of the draw. Use stationarity, divide by $J$, then remove the cap. The same argument for the speed alone gives $\mathbb E a(0)=\nu$: for example, integrate the speed over $J$, discard the initial truncated residual, and sum the fresh requirements drawn by $J$, of expectation $\nu J$. The single partial fresh requirement costs at most the largest fresh draw, with second moment bounded by $\nu J\,\mathbb E S^2$ by bounding its square by the sum of squares. In particular
$$
                 \mathbb E I_i(t)=(1-\rho_{i,r})t .              \tag{3}
$$

A preempted residual need not have the usual renewal residual distribution in calendar time. Let $F_J$ be the effort actually spent on the initial residual by $J$. If $F_J>z$, during the first $z/2$ units of such effort the residual exceeds $z/2$. By (2),
$$
             \Pr(F_J>z)\le C J z^{-2}\mathbb E[S^2\mathbf1_{\{S>z/2\}}]. \tag{4}
$$
For $J=h/r^2$ this proves $rF_J\to0$ in probability and in mean: the tail at fixed positive levels tends to zero, and above level one is bounded by $C h$ times the inverse square of the level.

Until time $t$ the clock's accumulated effort is its initial-residual effort plus the sum of the first $(N(t)-1)^+$ fresh requirements plus at most one partial fresh requirement. Thus count minus accumulated effort differs from
$$
                        -\sum_{n=1}^{(N(t)-1)^+}(S_n-1)
$$
by at most one plus initial effort and the largest fresh draw. After multiplication by $r$ the latter maximum up to $h/r^2$ tends to zero in probability by the finite-second-moment tail and the renewal intensity (union bound at draws). It is uniformly integrable by the same sum-of-squares estimate as above. The scaled maximum of the centered sums has bounded second moments: cut off at $C h/r^2$ renewals and apply the martingale maximal inequality, or stop at the number of fresh draws by that time, a stopping time for the draws with other primitives supplied independently. For the deterministic cutoff argument, on the exceptional event use (1) and bound the **completed** centered sum by the count plus total available effort. The centered routing sums satisfy the same maximal bound by bounded increments, the deterministic cutoff and (1).

We conclude:
1. The suprema of $\widehat E^e,\widehat E^s,\widehat E^p$ in norm on each fixed interval are uniformly integrable as $r\downarrow0$.
2. The errors are given up to $o_{\Pr}(1)$ uniformly by the scaled centered fresh partial sums (negative for the first two errors) at clocks $r^2 A_k^e(t/r^2)$ or $r^2D_k(t/r^2)$ as appropriate; an index shift of one is negligible by the maximum estimate. The fresh partial-sum processes in their own time parameters satisfy the joint functional central limit theorem and are independent of the initial state. No independence of the random time changes from the sums is asserted.

## 3. High counts, balances and Brownian approximation

In fact uniform integrability of the high counts gives
$$
                  \mathbb E\sup_{t\le h}\|\widehat Z_H(t)\|\to0. \tag{5}
$$
To see this, sample the original process on a deterministic grid with spacing $\epsilon/r$ up to $h/r^2$, including time zero. Its number of grid points is $O(1+h/(\epsilon r))$. The expected maximum of $r Z_k$ there, for $k\in H$, is at most
$$
 \epsilon+O(r+h/\epsilon)\,
           \mathbb E[Z_k(0)\mathbf1_{\{Z_k(0)>\epsilon/r\}}].
$$
Between points the change in counts is bounded by a constant times the number of renewals of all clocks. Using (1) and a union bound over grid intervals, their maximum after scaling has expectation at most $C\epsilon+o(1)$ for fixed $\epsilon$. Let $r\to0$ and then $\epsilon\to0$.

The exact class balance is
$$
             Z(t)-Z(0)=A^e(t)-(I_K-P^\top)D(t)+E^p(t),
$$
where $I_K$ is the identity. Multiplication by $Q_r$ and $C T(t)=\mathbf1 t-I(t)$ give
$$
 Q_r(Z(t)-Z(0))=(\rho_r-\mathbf1)t+I(t)
                +Q_r(E^e(t)+E^p(t))-C M_r E^s(t).
$$
Set $X_r=\widehat Z_L$, $Y_r=\widehat I$, and write
$$
 \begin{aligned}
 X_r(t)&=X_r(0)+W_r(t)+R_rY_r(t),\\
 W_r(t)&=G_r(t)-R_r b_r t
                  -R_r Q_{\cdot H,r}(\widehat Z_H(t)-\widehat Z_H(0)),\\
 G_r(t)&=R_r\{Q_r(\widehat E^e(t)+\widehat E^p(t))-C M_r\widehat E^s(t)\}.
 \end{aligned}                                                    \tag{6}
$$
Here $Y_{r,i}$ is continuous nondecreasing, starts at zero, and increases only where $X_{r,i}=0$, since idleness requires that the lowest-priority class also be empty. By (3),
$$
                         \mathbb E Y_r(h)=b_r h .                  \tag{7}
$$

The bounds in §§2–3 give tight suprema of both $W_r$ and $Y_r$ on a fixed interval. In particular $r^2(Z(t/r^2)-Z(0))\to0$ uniformly in probability by (5)–(6), **without** having to bound $X_r(0)$. Substitution into the exact class balance and invertibility of $I_K-P^\top$ give
$$
  r^2 A^e(t/r^2)\to\lambda t,\qquad
  r^2 D(t/r^2)\to\alpha t
$$
uniformly in probability. Thus in $G_r$ the fresh partial sums may be evaluated at the deterministic limiting clocks, with an error $o_{\Pr}(1)$ in supremum norm by their functional central limit theorem with continuous limits. Denote this deterministic-clock approximation using limiting coefficients by $\widetilde G_r$. It is independent of $X_r(0)$ for each $r$. Both $G_r$ and $\widetilde G_r$ converge in law to a Brownian motion $G$ with covariance rate
$$
 \Gamma=R\left[
 Q\left(\operatorname{diag}(\lambda_k c_{e,k}^2)
              +\sum_k\alpha_k\,\operatorname{Cov}(\Phi_k)\right)Q^\top
     + C\operatorname{diag}(m_k^2\alpha_k c_{s,k}^2)C^\top
             \right]R^\top,                                      \tag{8}
$$
where the $c^2$ are unitized variances. By (5) and §2, $W_r$ converges to $G(t)-Rb t$ and its supremum in norm is uniformly integrable.

For comparison with BDM, for a low test vector $\theta$ put $\vartheta=Q^\top R^\top\theta$. Then $\vartheta_L=\theta$ and $A^\top\vartheta$ vanishes on $H$ since $Q$ selects the low rows of $A^{-1}$. Thus $\vartheta_H$ is exactly the direction (5.20). Also $(I_K-P)\vartheta=M C^\top R^\top\theta$, so (8) gives
$$
                         q(\vartheta)=\tfrac12\theta^\top\Gamma\theta
$$
in their (5.19).

## 4. A regulator bound

We record the deterministic estimate needed for (6). For all sufficiently small $r$ there is a common constant $C$ such that
$$
                   |Y_r(h)|_1\le C\sup_{0\le t\le h}\|W_r(t)\| .  \tag{9}
$$
Here only nonnegativity of $X_r$, continuity, monotonicity and the support property of $Y_r$, and $R_r\to R$ completely $\mathcal S$ are used. This is a form of the oscillation estimate for reflection problems; we give a proof for precisely the bound we need.

First, no principal submatrix $D$ of $R$ admits $v>0$ with $Dv\le0$. Otherwise take a minimal-size such submatrix and choose $w>0$ with $Dw>0$. For $c=\max_i w_i/v_i$, the vector $cv-w$ is nonnegative, has at least one zero, and has strictly negative image under $D$. Restricting to its nonempty positive support contradicts minimality.

If (9) fails along $r\to0$, normalize a violating sequence by $a=|Y_r(h)|_1>0$ so that $W_r/a\to0$ uniformly. Pass to a fixed nonempty set of indices where the final regulator is positive. Restrict to these coordinates: all omitted regulators vanish throughout. On the retained indices $X_r(0)/a$ is bounded, since each coordinate attains zero somewhere and the normalized regulator is bounded. Pass to converging initial vectors. Reparametrize the regulator by $s=|Y_r(t)|_1/a\in[0,1]$. The reparametrized $Y_r(t)/a$ is well defined even on plateaus, by monotonicity, and is 1-Lipschitz in the sum norm. Extract a uniform limit $y(s)$ with $\sum_i y_i(s)=s$. If $D$ is the corresponding principal submatrix of $R$, the limiting state is $x(s)=x(0)+D y(s)\ge0$. Where $x_i(s)>0$ the coordinate $y_i$ is locally constant: on a small compact interval of strict positivity, (6) makes the prelimit state positive at all original times mapping there. At a common differentiability point in $(0,1)$ let $J=\{i:y_i'(s)>0\}$. This is nonempty, and $x_i(s)=x_i'(s)=0$ there for $i\in J$. Hence $D_{JJ}y'_J(s)=0$, a contradiction. This proves (9).

## 5. The limiting BAR by a short interval

For every sequence $r\to0$ extract simultaneous subsequential limits of the stationary laws of $X_r(0)$ and their conditional laws given that station $j$ is idle, $1\le j\le d$, on the compact product $[0,\infty]^d$. The conditioning probabilities are $r b_{r,j}>0$ by (3). The $j$th conditional limit is supported on $\{x_j=0\}$. For each fixed $\theta\le0$ use $f(x)=e^{\langle\theta,x\rangle}$ on the finite orthant. Extend continuously to the compact product using $e^{0\cdot\infty}=1$ coordinatewise. Denote prelimit expectations by $\phi_r,\phi_{r,j}$ and the limits by $\phi,\phi_j$. Separately, for Taylor estimates on $\mathbb R^d$ take a smooth extension of $f$ off the finite orthant with bounded values and bounded first three derivatives, for example by smoothing a lower cutoff on each argument that leaves all nonnegative arguments unchanged.

Let $U_r=\sup_{t\le h}\|W_r(t)\|$. The fundamental theorem of calculus on the segment from $X_r(0)+W_r(h)$ to $X_r(h)$, together with (6) and (9), gives
$$
 \begin{aligned}
 f(X_r(h))-f(X_r(0))
    &= f(X_r(0)+W_r(h))-f(X_r(0))\\
    &\quad+\int_0^h \nabla f(X_r(t))^\top R_r\,dY_r(t)+\mathcal R_r,\\
 |\mathcal R_r|&\le C|Y_r(h)|_1\min(1,U_r).
 \end{aligned}                                                     \tag{10}
$$
Indeed every point on that segment and every $X_r(t)$ is within $C U_r$ of $X_r(0)$, and the gradient is bounded and Lipschitz. The regulator is continuous so the choice of values at jumps is immaterial. By stationarity and the actual idle-time definition, the expectation of the integral is **exactly**
$$
           h\sum_j b_{r,j}\langle\theta,(R_r)_{\cdot j}\rangle
                                      \phi_{r,j}(\theta).         \tag{11}
$$

The remainder is $o(h)$ in iterated limits:
$$
                \lim_{h\downarrow0}\limsup_{r\downarrow0}
                                h^{-1}\mathbb E|\mathcal R_r|=0 . \tag{12}
$$
Indeed for fixed $\epsilon\in(0,1)$ its expectation on $U_r\le\epsilon$ is at most $C\epsilon h$ by (7). On the complement use (9) to bound by $C\mathbb E[U_r\mathbf1_{\{U_r>\epsilon\}}]$. For fixed $h$ the supremum is uniformly integrable and converges in law to $U=\sup_{t\le h}\|G(t)-Rb t\|$. The limsup is bounded by $C\mathbb E[U\mathbf1_{\{U\ge\epsilon\}}]$, which is $o(h)$ for fixed $\epsilon$ by the Gaussian maximum tail, or the bound $\mathbb E U^4=O(h^2)$ for $h\le1$. Let $\epsilon$ tend to zero.

For the free increment on the first line of (10), at fixed $h$ we may replace $W_r(h)$ by $\widetilde G_r(h)-Rb h$ up to $o(1)$ in expectation by boundedness and Lipschitz continuity. This vector is independent of $X_r(0)$ before taking the limit. Replacing $\widetilde G_r(h)$ by an independent $G(h)$ also costs $o(1)$, since weak convergence controls integrals uniformly over the bounded Lipschitz family of translates of $f$. A second-order Taylor expansion with bounded third derivatives, uniform over starting points in the orthant, now gives the expectation
$$
       h\big(\tfrac12\theta^\top\Gamma\theta
                          -\langle\theta,Rb\rangle\big)\phi_r(\theta)
                       +O(h^{3/2})+o_{r\to0}(1).                  \tag{13}
$$
The mean and covariance here are those of the free increment. No moment of the starting **low** counts is used.

The left side of (10) has expectation zero. Take the chosen subsequence limit at fixed $h$, divide by $h$, and let $h$ decrease to zero using (11)–(13). This proves, on every face of the closed negative orthant,
$$
     \tfrac12\theta^\top\Gamma\theta\,\phi(\theta)
       +\sum_j b_j\langle\theta,R_{\cdot j}\rangle
                       (\phi_j(\theta)-\phi(\theta))=0 .          \tag{14}
$$

## 6. Full mass and identification

Let $x_D$ be the probability in the unconditional compactified limit that all coordinates in $D$ are finite, and $x_D^{(j)}$ the analogous boundary probabilities. In (14) put $\theta=-\epsilon c$ for $c$ positive exactly on $D$ and zero elsewhere. Divide by $-\epsilon$, let $\epsilon\downarrow0$, then vary the positive entries of $c$. Bounded convergence gives
$$
                \sum_j R_{ij} b_j(x_D^{(j)}-x_D)=0\qquad(i\in D).
$$
These arrays are monotone under inclusion, are one on the empty set, and satisfy $x_D^{(j)}=x_{D\setminus\{j\}}^{(j)}$ since the $j$th boundary coordinate is zero. By the assumed tight system, BDM Definition 4.2, all equal one. Hence every limit in (14) represents a genuine probability on the finite orthant. BDM Lemma 4.1, under the retained complete $\mathcal S$ and positive-definiteness assumptions, identifies the unique stationary reflecting Brownian law. The argument works for every subsequence. Equation (5) includes the required high-count convergence, proving the theorem.

The proof uses the matrix tightness assumption only in this final step. For example, if $R$ is lower triangular with positive diagonal, the same full-mass assertion follows directly by induction on prefixes of coordinates as in the [FBFS probability lemma](../fbfs-heavy-traffic/PROOF.md), even when the algebraic system on arbitrary monotone arrays is not tight.

