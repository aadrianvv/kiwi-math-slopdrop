# The prescribed order of an antichain

[Fishburn (1991)](https://doi.org/10.1016/0097-3165(91)90038-I) and [Fishburn (1998)](https://doi.org/10.1023/A:1006191313973) ask to maximize the proportion of linear extensions putting a specified antichain of $m$ elements in a specified order, among all posets on those elements and $N$ additional ones. Write $r_m(N)$ for this maximum. We give its exponential rate up to polynomial factors for every fixed $m\ge2$ by an explicit optimization in $2m+1$ real parameters. We also give a polynomial-time finite approximation to the **failure probability** $1-r_m(N)$ within a polynomial factor. Both conclusions allow completely unrestricted ambient posets.

Choose nonnegative integers $a+b=N$ and weakly increasing lists
$$
 0\le p_1\le\cdots\le p_m\le a,\qquad
 0\le q_1\le\cdots\le q_m\le b .
$$
Let $W$ count the words with $a$ letters L and $b$ letters U such that the number of L's by time $p_i+q_i$ is at least $p_i$ for each $i$. For $1\le i<m$ let $W_i$ count those words which additionally have at least $p_{i+1}$ letters L by time $p_{i+1}+q_i$. Put
$$
  \rho_m(N)=\min_{a,b,p,q}\max_{1\le i<m}\frac{W_i}{W}.
$$
Every count is positive and can be evaluated by a lattice-path recurrence on an $(a+1)\times(b+1)$ array, so this finite expression requires only polynomial time for each fixed $m$.

**Theorem.** With $D=(N+m)!/N!$,
$$
  \frac{\rho_m(N)}{D}
    \le 1-r_m(N)\le D(m-1)\rho_m(N).                              \tag{1}
$$
In particular for a positive constant $\gamma_m$ given explicitly below,
$$
   1-r_m(N)=\exp\{-\gamma_m N+O_m(\log(N+2))\}.                     \tag{2}
$$

## Reduction to two chains

Write the prescribed order as $x_1,\ldots,x_m$ from first to last. Put every outside vertex strictly below at least one $x_i$ into a set L, and put all other outside vertices into U. Thus no element of U precedes one of L, and since the $x_i$ form an antichain, all their successors are in U. Condition on the order induced by a uniform extension within L and within U, respectively. In any nonempty class they become chains
$$
 L_1<\cdots<L_a,\qquad U_1<\cdots<U_b.
$$
Write $p_i$ for the last L predecessor index of $x_i$, using zero if absent, and $q_i+1$ for the first U successor index, using $b+1$ if absent. At this stage the lists need not be increasing.

A word giving the outside interleaving is feasible exactly when it satisfies two sets of requirements.

* The internal requirements $L_{p_i}<U_{q_i+1}$ for every $i$, using formal endpoints $L_0$ before and $U_{b+1}$ after the word. These are precisely the constraints defining $W$.
* Any other cross relations $L_j<U_k$ of the poset, also lower bounds on the L count at fixed times.

Indeed each marked element can then be inserted in any gap between its indicated endpoints, independently of the others, with arbitrary order in a common gap. Each feasible word contributes between one and $D$ extensions. It permits an extension reversing $x_i,x_{i+1}$ precisely when $L_{p_{i+1}}<U_{q_i+1}$, the extra constraint in $W_i$, since one may put $x_{i+1}$ as early and $x_i$ as late as possible.

Under the uniform law on words satisfying just the internal requirements, imposing the other cross relations can only increase the chance of any one such reversal being possible. Here is a path proof. Pair a word $A$ satisfying the other relations but failing the extra constraint with a word $B$ satisfying the extra constraint, both satisfying the internal requirements. At the extra time the L count of $B$ exceeds that of $A$. Exchange the segments between their last equality before and first equality after this time. The new $A$ satisfies both the other relations and the extra constraint, while the new $B$ fails the extra constraint. Both still satisfy the internal requirements. This exchange is injective by repeating it at the same time. Counting pairs proves the conditional probability claim.

Consequently the failure probability in this class is at least $\max_i W_i/(DW)$. If either list is not increasing weakly then for some adjacent pair the extra requirement follows from an internal one, so that this maximum is $1/D$. Otherwise it is at least $\rho_m(N)/D$ by definition. Averaging proves the lower bound in (1). For the upper bound take the two chains and only the relations $L_{p_i}<x_i<U_{q_i+1}$ with their transitive consequences, using minimizing lists. No marked elements become comparable. There are exactly $W$ feasible words and any failure involves an adjacent reversal, so that at most $\sum_i W_i$ words permit a failure. The insertion bound proves (1).

## A fixed-dimensional rate formula

Now take $a+b=1$ and the same ranges for $p,q$, all real. A checkpoint list consists of pairs $(t_j,u_j)=(p_j+q_j,p_j)$ in increasing order of time, allowing ties. Include endpoints $(0,0)$ and $(1,a)$. Let $\Phi$ denote the maximum of
$$
  \sum_j f(z_{j+1}-z_j,\ t_{j+1}-t_j-z_{j+1}+z_j),
  \qquad f(x,y)=(x+y)\log(x+y)-x\log x-y\log y
$$
over $z$ with endpoints $0,a$, $z_j\ge u_j$ and $0\le z_{j+1}-z_j\le t_{j+1}-t_j$, using $0\log0=0$. Let $\Phi_i$ be the same maximum after inserting $(p_{i+1}+q_i,p_{i+1})$ between checkpoints $i$ and $i+1$. Then
$$
         \gamma_m=\max_{a,b,p,q}\min_{1\le i<m}(\Phi-\Phi_i).          \tag{3}
$$
This is positive. Take $a=b=1/2$ and $p_i=q_i=(i-1)/(2(m-1))$. The unconstrained entropy $\log2$ is attained by the straight line $z=t/2$, and each inserted checkpoint excludes that unique maximizing line by strict concavity of binary entropy on nonzero segments.

For integer parameters scaled by $1/N$, the log word counts are $N\Phi+O_m(\log(N+2))$ and $N\Phi_i+O_m(\log(N+2))$. Indeed fixing the L counts at the checkpoints gives a product of binomial coefficients. Stirling's bound gives the corresponding objective up to the stated error, and there are only polynomially many count vectors. Conversely rounding every maximizing $Nz_j$ down to the nearest integer respects all constraints, as the times and lower bounds are on the grid. This costs $O_m(\log(N+2))$ in the scaled objective by the modulus of continuity of $x\log x$.

Finally each maximum varies by $O_m(\eta\log(2/\eta))$ when parameters change by at most $\eta\in(0,1/2]$. Interpolate the maximizing heights linearly to a nondecreasing $1$-Lipschitz path $z(t)$. For the new list with primes, including endpoints, take
$$
 z'(t)=\max\{\min(z(t),a'),\ \max_j(u'_j-(t'_j-t)_+)\}.
$$
This has the required endpoints, is nondecreasing and $1$-Lipschitz, and satisfies all the new constraints. Since $z(t)\ge u_j-(t_j-t)_+$, the change in height uniformly is $O(\eta)$. Evaluating at the shifted times and applying the same continuity bound, then reversing roles, proves the assertion. Thus (3) attains its maximum on the compact parameter set. Rounding $Na,Np_i,Nq_i$ down and taking the remaining letters for U gives a legal grid approximation with $\eta=1/N$. Equations (1) and (3) now give (2). $\square$

## Closed form for a prescribed triple

For $m=3$ we obtain
$$
          \gamma_3=\log(3\sqrt3/4).
$$

First one may take $(p_1,q_1)=(0,0)$ and $(p_3,q_3)=(a,b)$. Indeed at the integer level dropping the first and last internal requirements decreases each probability $W_i/W$ weakly, by the path exchange argument with these two requirements playing the role of the other relations. The new extra requirements are stronger still. Pass to the rate by grid approximation.

Write the middle checkpoint as $(a-u,y)$ in L and U counts. Assume $a,b>0$, since otherwise the rate vanishes. It may be taken on or above the straight line in L height, so $u/a+y/b\le1$. If below, moving it onto the line at the same time leaves the unrestricted optimum unchanged and strengthens both extra requirements. By concavity of entropy, the best path goes straight to the checkpoint and then straight to the end. Indeed the objective as a function of its L height at that time is concave, maximized at the straight line without the requirement. The first reversal forces all the first $a-u$ letters to be L, and the second forces all the last $b-y$ letters to be U, in normalized units. Either condition implies the middle requirement. Thus the quantity to maximize is
$$
 F=f(a-u,y)+f(u,b-y)-M,\qquad M=\max\{f(u,b),f(a,y)\}.
$$

We can assume $f(u,b)=f(a,y)$. For instance if $f(u,b)<f(a,y)$, increase u until equality or the straight line. The first two terms together are nondecreasing since $ (a-u)(b-y)\ge uy$ (differentiate in u). On reaching the straight line keep moving along it toward increasing u and decreasing y until equality. The first two terms together remain $f(a,b)$ while M decreases. The other case is symmetric.

Now take $M>0$ (zero gives no gain) and define g by $f(t,g(t))=M$ for $t>0$. Thus $y=g(a)$, $u=g(b)$. The function g is log-convex. Indeed set $v=g(t)/t$, $B=\log(1+1/v)$ and $\beta=\log(1+v)/B$. Implicit differentiation gives $g'=-\beta$ and
$$
 \frac{gg''}{(g')^2}=\frac{(1+v/\beta)^2}{(1+v)B}\ge1
$$
because $v/\beta\ge B$ and $vB\le1$.

Write $w=a+b=1$. Subtracting the losses from the two equal entropies M gives
$$
 F=M-\int_0^y\int_0^u
 \left(\frac1{a+s-t}+\frac1{b+t-s}\right)\,dt\,ds.
$$
This follows by integrating $\partial_1\partial_2 f(x,y)=1/(x+y)$. Boundary zeros in denominators are interpreted by limits. With independent uniforms $S,T$ on $[-1/2,1/2]$, the integral is
$$
 uy\,\mathbb E\,K\big(a-w/2+(y-u)/2+yS-uT\big),\qquad
 K(h)=\frac1{w/2+h}+\frac1{w/2-h}.
$$
The expectation can only decrease if the deterministic shift is removed, by evenness and convexity on $(-w/2,w/2)$ and symmetry of the random part. It can only decrease further on replacing both widths by their arithmetic mean, by convexity and exchangeability of $S,-T$. Finally reduce both to $g(w/2)$, possible by convexity of g, using monotonicity of K in absolute value. Also $uy\ge g(w/2)^2$ by log-convexity. Consequently F is bounded above by its value at $a=b=w/2$ and $u=y=g(w/2)$. This comparison uses the displayed algebraic formula for F, so no straight-line feasibility at the comparison point is required. The widths are admissible for the integral since $2g(w/2)\le y+u\le w$.

Writing $\alpha=1-2g(1/2)$, the resulting bound becomes
$$
 F\le f(\alpha,1-\alpha)-\tfrac12 f(1-\alpha,1).
$$
Its derivative is $\tfrac12\log((1-\alpha)(2-\alpha)/\alpha^2)$, giving the maximum at $\alpha=2/3$. Substitution gives the stated value, attained by $a=b=1/2$ with middle checkpoint $(1/3,1/6)$.

See the [source notes and limitations](supporting/extensions/component-prior.md).
