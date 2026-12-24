# The smallest attainable parallel chip-firing period above a chip threshold

**Research draft.** In [Ji, Li and Wang](https://arxiv.org/abs/2407.15889v3), immediately before Theorem 3.10, $T_c(D)$ is the minimum least eventual period over all starting configurations with **at least** $c$ chips. Their question following Conjecture 5.1 asks whether its limiting value is attained already at specified thresholds on two families of orientations. We propose an exact formula for all finite nonempty digraphs. The [companion draft](../r119-chip-firing-maximum-periods/PROOF.md) treats the set of periods at **exactly** $c$ chips and the maximum over orientations.

We use the rule illustrated in the source's directed cycle example. A vertex with at least its outdegree fires once in parallel, sending one chip along each outgoing arc. Vertices of outdegree zero have no effect. Write $d_i$ for outdegrees, $e_i$ for indegrees, and $a_{ji}$ for the number of arcs from $j$ to $i$.

For a sink strongly connected component $S$ with positive outdegrees, let $r$ be the primitive positive integer vector satisfying
$$
 d_i r_i=\sum_{j\in S}a_{ji}r_j,\qquad i\in S,
$$
and put $R(S)=\max_{i\in S} r_i$. For a singleton sink of outdegree zero put $R(S)=1$.

**Theorem.** If there is a vertex of outdegree zero then $T_c(D)=1$ for every $c$. Otherwise
$$
T_c(D)=\begin{cases}
1 & c\le |E|-|V|,\\
\min_{S\ \mathrm{sink}} R(S) & c>|E|-|V|.
\end{cases}
$$
In the second range the indicated period is realizable at every sufficiently large **exact** chip total. In particular $T_c(D)$ has at most one jump.

## Lower bound

A vertex of outdegree zero can store arbitrarily many chips without changing the state. Suppose henceforth that all outdegrees are positive. Up to $|E|-|V|$ chips one can place $d_i-1$ chips at every vertex, obtaining a fixed configuration with at least the required total. Above that count some vertex fires in every round. On a periodic orbit only vertices of sink components can fire, by summing flow balance over the components in topological order as in the companion draft. Choose a sink component with a firing. Over a period $T$ its firing counts are a nonzero nonnegative vector in the displayed kernel. The kernel is one-dimensional and has a positive generator by irreducibility of the random walk (multiply a kernel vector coordinatewise by the outdegrees to obtain a stationary measure). The equations are integral, so a primitive positive integer generator exists. The counts are an integer multiple of it by primitivity. In particular $T\ge R(S)$.

## A schedule attaining the bound

Work inside one such component and abbreviate $R=R(S)$ and $p_i=r_i/R$. Write $U=\{i:p_i=1\}$ and $B=S\setminus U$. We force $U$ to fire every round. We construct integer cumulative firing functions $f_i(t)$ for all integer $t$, with
$$
 f_i(t+R)=f_i(t)+r_i,\qquad f_i(t)=t\quad(i\in U).
$$
An additive offset in a cumulative count is harmless. For $i\in B$ require
$$
 f_i(t+1)=\min\left(f_i(t)+1,\left\lfloor\frac{\sum_j a_{ji} f_j(t)}{d_i}\right\rfloor\right).\tag{1}
$$
We will obtain nondecreasing functions. The second term then implements the firing threshold.

Define $F$ by using the right side of (1) for $(Ff)_i(t+1)$ and fixing the functions on $U$. This map preserves the shift rule by balance, is order preserving, and sends nondecreasing functions to nondecreasing functions. The upper function $g_i(t)=\lfloor p_i t\rfloor$ satisfies $Fg\le g$, since the second term is at most $\lfloor p_i t\rfloor$.

To bound iteration from below, choose nonnegative integers $M_i$, zero on $U$, with
$$
 d_i M_i-\sum_j a_{ji}M_j\ge d_i+e_i\quad(i\in B).
$$
Indeed, the matrix on $B$ has nonnegative inverse. A negative minimum of $M_i/p_i$ for a vector with nonnegative left sides would propagate to every in-neighbor and hence to $U$, a contradiction. This also proves invertibility by considering both signs of a kernel vector. Solve with equality over the rationals and multiply by a common denominator. For empty $B$ no inequalities are needed.

Now $h_i(t)=g_i(t)-M_i$ satisfies $Fh\ge h$. The first term suffices since $p_i\le1$, and the numerator of the second is at least
$$
 d_i p_i t-e_i-\sum_j a_{ji}M_j\ge d_i(p_i t+1-M_i).
$$
Thus the iterates of $g$ decrease and stay above $h$. Only $R$ time coordinates per vertex need to be tracked, and they are integers, so iteration reaches a fixed point $f$ in finitely many steps.

For $i\in B$ set
$$
 c_i(t)=\sum_j a_{ji} f_j(t)-d_i f_i(t).
$$
This is periodic by balance and nonnegative by (1) and monotonicity of $f_i$. Equation (1) says exactly that the increment of $f_i$ is one when $c_i(t)\ge d_i$ and zero otherwise. On $U$ use the same expression for $c_i(t)$ plus a constant chosen large enough to keep $c_i(t)\ge d_i$ throughout one period, hence throughout time. The differences of these chip counts give precisely the parallel update. The constructed period $R$ is least by the firing-count lower bound. Adding arbitrarily many chips to any one vertex in $U$ preserves every decision and the least period.

Finally take a sink minimizing $R(S)$ and leave the rest of the graph empty. This proves the theorem. In the source's Theorems 3.10 and 3.15 and Corollary 3.17 the specified thresholds are all $|E|-|V|+1$, so the further prediction following Conjecture 5.1 follows with the stated definition of $T_c$. We do not assert attainability at that particular **exact** total.

## Finite replay

[../r119-chip-firing-maximum-periods/check.py](../r119-chip-firing-maximum-periods/check.py) constructs schedules by the fixed-point iteration, then runs the actual parallel update to check the first return and firing counts on all 1,625 strongly connected labelled loopless digraphs of orders two through four with no parallel arcs. This tests examples independently of the general argument.
