# When is a nonsingular M-matrix tight in the literal BAR system?

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This concerns the **algebraic system as printed**, not the truth of a steady-state convergence theorem. See [Braverman–Dai–Miyazawa, Definition 4.2 and (4.a)–(4.b)](https://arxiv.org/pdf/2302.05791) and [Dai–Ji–Miyazawa, v3, Definition 3.1, Theorem 3.1 and Corollary 4.2](https://arxiv.org/pdf/2404.13651v3). The printed linear conditions retain monotonicity of masses but not all the relations satisfied by probabilities. The distinction matters even for the identity matrix.

We use *nonsingular M-matrix* in the usual sense: off-diagonal entries nonpositive and the matrix and all principal submatrices nonsingular with nonnegative inverse. In particular its diagonal is positive. Given such an $R$ with index set $N$ and $b>0$, write the two collections of variables as deficits $z_D=1-x_D$, $v_D^j=1-x_D^{(j)}$. The conditions are

* all deficits are nonnegative, nondecreasing in $D\subseteq N$, zero at $\emptyset$, and $z_D\le1$;
* $v_D^j=v_{D\setminus\{j\}}^j$;
* for every $i\in D$,
$$
                    \sum_{j\in N}R_{ij}b_j(v_D^j-z_D)=0.       \tag{1}
$$

One may also require $v_D^j\le1$; the results are identical. A system is tight if only the all-zero deficits are possible. A matrix is tight if this holds for **every** $b>0$.

**Theorem.** Form the directed graph with edges $i\to j$ for $R_{ij}<0$. The matrix is tight if and only if there is a directed walk visiting every vertex, with repetitions allowed. For any individual $b>0$ such that $Rb\ge0$, the same equivalence holds for the pair $(R,b)$.

Equivalently the strongly connected components are totally ordered by reachability. Necessity of this ordering for a covering walk is immediate. Conversely, in the resulting ordered list one can visit all vertices of each component by a walk therein and exit towards the next component, since consecutive components must have a direct edge.

**Proof.** First, for any $b>0$ we have
$$
                              v_D^j\ge z_D\quad(j\in N).        \tag{2}
$$
Induct downwards on $|D|$. At $N$ there is equality by invertibility in (1). For $j\notin D$, use $v_D^j=v_{D\cup\{j\}}^j\ge z_{D\cup\{j\}}\ge z_D$. In the equations indexed by $D$, move all these outside terms to the right. The right sides are nonnegative, so multiplication by $R_{DD}^{-1}$ proves the remaining inequalities.

If $i\in D$ and $v_D^i=0$, then $z_D=0$ by (2) and every neighbor $j$ of $i$ along an outgoing edge satisfies $v_D^j=0$ by (1). Hence $v_{D\cup\{j\}}^j=0$. At a singleton $\{i\}$ the deficit $v_{\{i\}}^i=v_\emptyset^i$ is zero. Propagating along a covering walk proves $z_N=0$ and then all deficits vanish by (1) at $N$ and monotonicity.

Conversely suppose there is no covering walk. Take any $b>0$ with $Rb\ge0$; such vectors exist, e.g. $b=R^{-1}\mathbf1$. Run a chain with probabilities
$$
          p_{ij}=-\frac{R_{ij}b_j}{R_{ii}b_i}\quad(j\ne i),\qquad p_{ii}=0,
$$
killed with the unused row probability. Put $z_D=\mathbf1_{\{D=N\}}$ and let $v_D^i$ be the probability of visiting all of $N$ before killing, starting at $i$ and already crediting the vertices of $D$ as visited. This counts the initial vertex as visited, so the deletion rule and monotonicity hold. The empty-set probabilities are zero by assumption, and all full-set probabilities are one. For proper $D$ and $i\in D$, the target is not yet met and conditioning on the first step gives $v_D^i=\sum_j p_{ij}v_D^j$, exactly (1). For $D=N$ the equation also holds. Thus there is a nonzero solution.

**Why the qualifier on a fixed $b$ is useful.** For
$$
               R=\begin{pmatrix}1&-2&-2\\0&1&0\\0&0&1\end{pmatrix},
                  \qquad b=\mathbf1
$$
there is no covering walk but the pair is tight. The walk $1\to2$ forces $z_{\{1,2\}}=v_{\{1,2\}}^2=0$. Also $v_{\{1,2\}}^3=v_N^3=z_N$. Row 1 now gives $v_{\{1,2\}}^1=2z_N$, impossible by monotonicity unless $z_N=0$.

**Diagonal case and actual probabilities.** For $R=I_2$, every $b>0$ admits the explicit nonzero deficits
$$
               z_D=\mathbf1_{\{D=N\}},\qquad
               v_D^j=\mathbf1_{\{D\cup\{j\}=N\}} .
$$
This contradicts the stated diagonal case of the algebraic assertions cited above. The same matrix arises from two independent single-class stations with unit service means, so realizability as a queueing reflection matrix is not the missing condition. But this solution cannot come from actual limits of probability measures on $[0,\infty]^2$: it violates $z_{\{1,2\}}\le z_{\{1\}}+z_{\{2\}}$ for the event that at least one coordinate is infinite. For any nonsingular M-matrix, (2) at singletons forces $z_{\{i\}}=0$ for all $i$. Adding just that probability union bound in dimension $|N|$ therefore recovers full mass for **every** nonsingular M-matrix. No failure of the corresponding probabilistic tightness follows.
