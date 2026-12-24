# R007: joint compact endpoint tests without a total-variation *rate*

This is a Gaussian reference argument. It does not by itself prove a sharp
partition count or a conditioned lattice local limit. It explains a weaker
route to the joint compact endpoint estimates actually needed in §5 of
`equivalent.md`. A quantitative total-variation convergence theorem is
stronger, but a Hilbert–Schmidt estimate is not required for this route.

Fix a log width $R>0$ and take $T>2R+2$. Record both *raw* white sheets on
$(0,R]$ and $(T-R,T]$, moving the right record back to $(0,R]$. Before
conditioning they are independent; denote this fixed product law by $W_R$.
Let $A$ be the true finite-sheet survival with *any nonnegative* barrier and
any countable collection of monitoring times (a dense grid for a continuous
barrier). Write $Q_T$ for the true conditional endpoint-pair law.

**Uniform absolute continuity for the entire pair.** There is $K_R<\infty$,
independent of $T$, the monitoring set, and the nonnegative barrier, such that
for every Borel *joint*, not necessarily rectangular, endpoint event $E$,

$$Q_T(E)\le K_R\,W_R(E)^{1/2}.$$

To see this condition only on the two ordinary raw endpoint sheets, leaving
the middle sheet independent. For a realization $x$ of the two ends, let
$g_L(x)$ and $g_R(x)$ be their two inward exports: the cusp load at $R$
restricted to the left sheet and at $T-R$ restricted to the right sheet.
Both are centered Gaussian variables of variance at most $1/2$, by truncating
the corresponding complete half-line energy. A fresh pair $x'$ satisfies
$|g_L(x')|,|g_R(x')|<2$ with probability at least $3/4$ by Chebyshev and a
union bound; independence of the *conditioned* ends is not used.

At every middle time $R<t<T-R$, the only change incurred by replacing $x$
with $x'$ is the sum of two exported exponentials. Its upward change is
bounded by
$$ e^{R/2}(4+|g_L(x)|+|g_R(x)|)e^{-\min(t,T-t)/2}.$$
Drop all tests on the end caps. Divide each end into at most $\lceil R\rceil$
unit intervals (truncated final interval allowed). On any one, the true
finite field stays below $-1$ with probability at least the common $p>0$,
uniformly in $T$, by the unit-support theorem. If a surviving middle
realization is combined with this cap event, then the original nonnegative
barrier is certainly respected on that cap. Gaussian association first for
finite grids and then countable grids therefore recovers **the full bumped
event** at multiplicative price at most $p^{-2\lceil R\rceil}$. The bumped
barrier is nonnegative, so the argument is independent of its amplitude.

Apply the genuine two-end polynomial estimate to that full bumped event
(`finite_soft_polynomial`, with decay $1/2$) relative to the original full
survival. Fubini applied to the independent raw ends and middle then gives a
pointwise section bound $C_R(1+|g_L(x)|+|g_R(x)|)^\alpha P(A)$. Integrate
over $E$ and use Cauchy–Schwarz. The square of the weight has finite
expectation uniformly, since the two exports have Gaussian tails with their
variance bounded by $1/2$. This proves the claimed joint bound. The same
argument on a single end yields marginal domination. Any independent
randomization on either side can be adjoined by Fubini.

**Use for moving terminal tests.** If the ordinary reference probability
$W_R(E_T\mathbin\triangle E)$ tends to zero, then
$|Q_T(E_T)-Q_T(E)|\le K_R W_R(E_T\mathbin\triangle E)^{1/2}\to0$.
This also holds for bounded tests converging in $W_R$-probability.
Pointwise convergence of the two marginal probabilities and factorization on
measurable rectangles give convergence on the algebra of their finite unions.
The displayed joint domination lets one extend to every fixed Borel test by
approximating by that algebra in the fixed probability $W_R$. In particular
there is no need to prove a uniform total-variation *rate* to handle an
ordinary approximation converging to a fixed test. Pointwise convergence
alone would not justify arbitrary unrelated tests changing with $T$.

The end width $R$ here is fixed first. In a macroscopic interval $[aM,bM]$,
$a>0$, the corresponding width is fixed. Remove the lower cutoff $a$ only
after the fixed-window limit using the separate near-zero estimates.
