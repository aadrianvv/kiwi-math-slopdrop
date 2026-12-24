# Sharp $N^{-2/3}$ and $N^{-1}$ relaxation gaps for the Whittle index rule without global attraction

**Research draft. Proposed proof, pending independent review. Companion to [Sharp spectral rates](PROOF.md).**
We give strictly positive, rational, indexable examples in which
the **actual Whittle index policy** attains the sharp critical rate
for the best policy, although the deterministic discrete-time
population map has period-two orbits arbitrarily close to the LP
population. Compare the globally attracting regime of [Gast–Gaujal–Yan](https://doi.org/10.1007/s11134-023-09875-x). The examples have nine and five states respectively.
The gap here is **per arm against the LP**, not the loss of Whittle
relative to the finite-system optimum. This addresses rate phenomena
in [ORdős 036](https://ordos-problems.github.io/problems/weber-weiss-whittle-index-asymptotic-optimality.html),
not its full structural characterization. We work in discrete
synchronous time, not with the continuous-time mean-field ODE.

## 1. Two bandits

Use $N$ identical arms, $N$ even, exactly $N/2$ active at each time.
Write
$$
 \delta=1/8,\qquad q=1-\delta,\qquad
 \beta=1/2,\qquad a=\delta/2.
$$
Choose one or two modes. There is a hub $h$, and for each mode $i$
four states $(i,\sigma,b)$, with sign $\sigma\in\{-1,+1\}$ and
label $b\in\{0,1\}$. The coefficients are
$$
 \begin{array}{c|cc}
 &c_1&c_2\\ \hline
 \text{one mode}&\delta/\beta&-\\
 \text{two modes}&2\delta/\beta&-\delta^2/(a\beta)
 \end{array}
$$
(thus $1/4$ in the first case and $1/2,-1/2$ in the second).
Whenever entering mode $i$ with sign $\sigma$, draw the label afresh
with probability $(1+\sigma c_i)/2$ of $b=1$. A reset chooses
uniformly between the hub and each mode, choosing a fair sign if
a mode is chosen, then draws the label by this same rule.

* At the hub, action $A\in\{0,1\}$ sends the arm to mode one with
  sign $2A-1$ with probability $\beta$, otherwise to a reset.
  Action one is active.
* In a mode the transition ignores the action. With probability
  $q$ stay in that mode and reverse sign. In the two-mode example
  only, if currently in mode one, use another probability $a$ to
  move to mode two and reverse sign. In all cases use the remaining
  probability for a reset.

All transitions are strictly positive. Rewards are one at the hub
under either action. In a mode reward is one for taking action $b$,
zero for the other action.

**Proposition.** Both models are indexable. For any tie rule the
Whittle policy has limiting expected average reward $R_{\rm W}(N)$
per arm from every initial state, and
$$
 1-R_{\rm W}(N)=
 \begin{cases}
   \Theta(N^{-1}) &\text{one mode},\\
   \Theta(N^{-2/3}) &\text{two modes}.
 \end{cases}
$$
Here one is the LP optimum. The same rates hold for the best
hard-budget policy.

## 2. Indexability and the all-policy obstruction

Add subsidy $\nu$ to passivity. Away from the hub the index is
$1$ at label one and $-1$ at label zero because the two transitions
coincide there. For the hub comparison use the single-arm
average-reward Bellman equation, which holds with a bias function
since every stationary policy has a positive transition matrix.
Let $d_i$ be the difference between the bias averaged over the
fresh label at sign $+$ and sign $-$ in mode $i$. The maximized
one-step subsidized rewards at labels one and zero are
$\max(1,\nu)$ and $\max(0,1+\nu)$. Their difference is
$-\bar\nu$ with $\bar\nu=\max(-1,\min(1,\nu))$.
Subtracting the two sign equations cancels the resets, giving
$$
 (1+q)d_2=-c_2\bar\nu,\qquad
 (1+q)d_1=-c_1\bar\nu-a d_2,
$$
with the second-mode terms omitted for one mode. Thus the active
minus passive advantage at the hub is
$$
 -\nu+\beta d_1
 =-\nu-\beta\bar\nu\left(\frac{c_1}{1+q}
                    -\frac{a c_2}{(1+q)^2}\right).
$$
It changes sign exactly at zero. This proves indexability, with
priority label one, then hub, then label zero.

Mix equally at the hub and use the prescribed labels elsewhere.
The invariant population $\mu$ is strictly positive and symmetric
under sign reversal and label complementation, so this policy has
stationary activation $1/2$ and attains LP reward one. To see
uniqueness and the critical spectrum, use unrotated signed
coordinates
$$
 x_i^{\rm raw}=\frac12\sum_{\sigma,b}\sigma X_{i,\sigma,b},
 \qquad L=\sum_{i,\sigma,b}(b-1/2)X_{i,\sigma,b}.
$$
Write $m=X_h$ for hub mass. The pure active fraction prescribed
outside the hub is $(1-m)/2+L$. When feasible, following those
prescriptions makes hub active mass $m/2-L$.
The population totals (hub and each mode) evolve by a positive
stochastic matrix independent of the actions, so their difference
modes contract. After one deterministic mean step all conditional
label proportions are refreshed, hence $L=\sum c_i x_i^{\rm raw}$.
On that refreshed subspace the signed coordinates under the
supported linear rule evolve by the **negative** of the matrix
$$
       G=\begin{cases}
          (q+\beta c_1)=(1), &\text{one mode},\\[2mm]
          \begin{pmatrix}1+\delta&-\delta^2/a\\
                          a&1-\delta\end{pmatrix},
                          &\text{two modes}.
       \end{cases}
$$
Indeed the first signed coordinate has mean
$-q x_1^{\rm raw}-\beta L$, and the second has mean
$-a x_1^{\rm raw}-q x_2^{\rm raw}$.
Refreshed populations are determined by their totals and signed
coordinates, and the remaining quotient is killed in one step.
In two modes $G-I$ is nonzero and has square zero. Thus the
hard-budget linearization on zero-sum deviations has spectral
radius one and longest unit Jordan chain one or two, respectively,
at eigenvalue $-1$. It has no eigenvalue $+1$. Any LP optimizer
must use only reward-one actions; its population difference from
$\mu$ would be fixed by this linearization, hence zero, and the
budget fixes the hub split. This proves uniqueness.

The lower bounds now follow from the theorem of [the companion
proof](PROOF.md), since positive kernels give projected noise
and the only mixed state is the hub. Furthermore small nonzero
perturbations along a real $-1$ eigenvector alternate exactly
between opposite perturbations of $\mu$: both stay in the
neighborhood where the hub can meet the budget without forbidden
actions. The deterministic Whittle map therefore does not have a
globally attracting fixed point.

## 3. The actual index dynamics

Let $\operatorname{clip}_b(t)=\max(-b,\min(b,t))$. Whittle chooses
hub active mass $m/2-\operatorname{clip}_{m/2}(L)$, and the fraction
of arms taking the wrong label is exactly
$|L-\operatorname{clip}_{m/2}(L)|$.
Ties do not affect the transition law of population counts or the
reward: actions outside the hub have no transition effect, and the
hub split is fixed. The count chain has strictly positive transitions
and hence converges to its unique stationary law. Work in that law,
adjoining a fair independent sign $\theta$ which reverses at each
step. This preserves stationarity of the joint process even though
the auxiliary sign is periodic.

Write $x_i=\theta x_i^{\rm raw}$, $s=\beta\sum c_i x_i$,
$B_t=\beta m/2$, $B=\beta\mu_h/2>0$, and
$$
 Y=\theta\beta L,\qquad w=Y-\operatorname{clip}_{B_t}(Y).
$$
Then $1-R_{\rm W}(N)=E|w|/\beta$. We have
$$
 E(B_t-B)^2+E(Y-s)^2=O(1/N). \tag{1}
$$
For the first term, the totals follow their fixed positive
stochastic matrix plus a centered innovation of second moment
$O(1/N)$. On the zero-sum space the powers decay geometrically;
iterate backward in stationarity, or iterate forward and use the
$L^2$ triangle inequality and geometric summation. For the second,
given the current modes and signs before the fresh labels are
drawn, the labels are independent with their specified probabilities.
Thus $Y-s$ has conditional mean zero and conditional second moment
$O(1/N)$. This conditional description is valid also in stationarity
by generating the current state by a transition from the preceding
one.

It is convenient to use a fixed boundary. Put
$F(u)=\frac12\operatorname{dist}(u,[-B,B])^2$. Then
$F'(u)=u-\operatorname{clip}_B(u)$ is 1-Lipschitz. There exists
$e$ such that
$$
 w=F'(s+e),\qquad |e|\le |Y-s|+|B_t-B| . \tag{2}
$$
For nonzero $w$ take $s+e=w+B\operatorname{sgn}(w)$; otherwise
take $s+e=\operatorname{clip}_B(Y)$. In particular
$(s+e)w=B|w|+w^2$.

Use primes for the next time, so the sign in the new signed
coordinates has been reversed. The exact equations become
$$
 x_1'=q x_1+s-w+\xi_1,\qquad
 x_2'=a x_1+q x_2+\xi_2 \tag{3}
$$
(omit the second for one mode). Here $\xi_1$ is $Y-s$ plus the
centered signed transition innovation, and $\xi_2$ just the
corresponding innovation. **Conditional on the current modes and
signs and $\theta$, before current labels**, both $\xi_i$ have mean
zero and second moment $O(1/N)$ by conditional centering and (1).
They need not be independent of $w$. All state coordinates and
increments are bounded by model constants.

## 4. One mode

Here $s=\delta x_1$, $x_1'=x_1-w+\xi_1$. Stationarity of $x_1^2$
and the pre-label centering give
$$
 2 E x_1 w=E(w-\xi_1)^2\le 2 E w^2+O(1/N).
$$
But $\delta x_1 w=B|w|+w^2-ew$. Since $\delta<1$, (1)–(2)
and Young's inequality absorb the cross term, giving
$E|w|=O(1/N)$.

## 5. Two modes

Define
$$
 v=\delta x_1-(\delta^2/a)x_2,\quad
 s=2\delta x_1-(\delta^2/a)x_2,\quad
 p=s-\delta v,\qquad \gamma=\delta(2-\delta).
$$
By (3) we have
$$
 v'=v-\delta w+\zeta,\qquad
 s'=s+\delta v-2\delta w+\tau,\qquad
 p'=s-\gamma w+\kappa , \tag{4}
$$
where $\zeta=\delta\xi_1-(\delta^2/a)\xi_2$,
$\tau=2\delta\xi_1-(\delta^2/a)\xi_2$ and
$\kappa=\tau-\delta\zeta$ are pre-label centered with second moments
$O(1/N)$.

### 5.1 Quadratic energy at the boundary

Use $v^2/2+F(p)$. Convexity at $s+e$ for $F(p)$, and the
1-Lipschitz derivative upper bound at that same point for $F(p')$,
give
$$
 F(p')-F(p)\le w(p'-p)+\tfrac12(p'-s-e)^2 .
$$
Adding the kinetic energy increment cancels the terms $\delta vw$.
By (4) the resulting upper bound is
$$
 -\Big[\gamma-\tfrac12(\gamma^2+\delta^2)\Big]w^2
 +v\zeta + w\big[(1-\gamma)\kappa+\gamma e-\delta\zeta\big]
 +\tfrac12\big[(\kappa-e)^2+\zeta^2\big].
$$
The bracket is strictly positive for $\delta=1/8$. In expectation
$v\zeta$ vanishes and the cross terms with $w$ are absorbed by
Young's inequality. Therefore stationarity gives
$$
 E w^2=O(1/N). \tag{5}
$$

### 5.2 Contact with inward velocity

Stationarity of $v^2$ gives
$2\delta E(vw)=E(-\delta w+\zeta)^2=O(1/N)$.
We need the same bound with absolute values. At a time $t$ when
$v_t w_t<0$, set $\sigma=\operatorname{sgn}(w_t)$. By (2),
$\sigma(s_t+e_t)=B+|w_t|$ and
$\sigma s_{t-1}\le B+|w_{t-1}|+|e_{t-1}|$.
The last equation in (4) gives
$s_t=s_{t-1}+\delta v_t-\gamma w_{t-1}+\kappa_{t-1}$.
Consequently
$$
 \delta |v_t|\le(1+\gamma)|w_{t-1}|+
 |e_{t-1}|+|e_t|+|\kappa_{t-1}|.
$$
Multiply by $|w_t|$ and use (1), (2), (5) and Cauchy–Schwarz.
The negative part of $v w$ has expectation $O(1/N)$, hence
$$
 E|v w|=O(1/N). \tag{6}
$$

### 5.3 Two moment identities

Let $g(v)=v|v|$ and $\Delta v=-\delta w+\zeta$. Since $g'$ is
2-Lipschitz,
$g(v')=g(v)+2|v|\Delta v+O((\Delta v)^2)$.
Expand $p'g(v')$ using $p'=p+\delta v-\gamma w+\kappa$ and take
expectations. The remainder costs $O(1/N)$ by boundedness of $p'$
and (5). The product of $-\gamma w+\kappa$ with
$2|v|\Delta v$ costs $O(1/N)$ by Cauchy–Schwarz. The terms
$\kappa g(v)$ and $(p+\delta v)2|v|\zeta$ have mean zero by
pre-label centering. The terms $-\gamma w g(v)$ and
$-(p+\delta v)2|v|\delta w$ have expected absolute value $O(1/N)$
by (6). Thus stationarity leaves
$$
 \delta E|v|^3=O(1/N),\qquad E v^2=O(N^{-2/3}).
$$
Similarly expand $p'v'$: the two leading drift terms are
$\delta E v^2-\delta E(pw)$, the other terms being zero or
$O(1/N)$ by pre-label centering, (5) and (6). It follows that
$E(pw)=E v^2+O(1/N)$. But (2) gives
$$
 p w=B|w|+w^2-e w-\delta v w .
$$
Equations (1), (2), (5) and (6) now imply
$B E|w|=O(N^{-2/3})$. This proves the required Whittle upper bound.

## 6. Indexability of the separate all-length family

For comparison, the examples for every chain length in §6.1 of
[the companion proof](PROOF.md) are also indexable, but the
Whittle upper bounds above are proved only for the specific
one- and two-mode systems here. In that other construction,
outside the hub the same label comparison gives indices $1,-1$.
Writing $r,c_i,H$ as in that construction, the active minus passive
advantage at the hub is
$$
  -\nu-\bar\nu\sum_{i=1}^{L-1} r^i c_i=-\nu,
$$
since $H(r)=1$. Indeed the initial path choice affects the reward
at age $i$ only through survival of $i$ successive undamped steps.
Equivalently, subtract the Bellman bias equations averaged over the
fresh labels on the two paths: the difference at age $i$ is
$-\bar\nu c_i$ plus $r$ times the difference at age $i+1$, with
the terminal future difference zero at return to the hub. All
reset terms cancel, regardless of the label law on reset. Thus the
hub index is zero there as well. The optimal-policy rates in that
family therefore occur even among indexable models.

