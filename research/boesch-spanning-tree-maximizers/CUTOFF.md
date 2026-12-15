# Almost regularity down to average degree $3n/5$

This is an extension of [DENSE](DENSE.md), using its §§2–3 and (6)–(7). All notation concerning tree optimality, the conjecture and its scope carries over.

**Theorem.** There exists an absolute $n_0$ such that, whenever $n\ge n_0$ and $2m/n\ge 3n/5$, **every** simple graph with $n$ vertices and $m$ edges maximizing the number of spanning trees has maximum and minimum degrees differing by at most one.

The argument uses global tree optimality a second time, not merely local optimality under single-edge exchanges.

## 1. The score of the limiting spectrum

Suppose there is a sequence of counterexamples, $n\to\infty$. Keep the hypotheses and notation of DENSE §§3–4. In particular $t=d+1$, $A$ is the complement adjacency matrix, $T=A/t$, and $H=(I+T)^{-1}$. Take a subsequence such that
$$
                       \rho_n=(n-t)/t\to\rho\le 2/3 .
$$
If $\rho<\sqrt 2-1$ the last argument in DENSE §4 already gives a contradiction. Hence suppose $\sqrt2-1\le\rho\le 2/3$.

For any graphs with these edge counts and all degrees $d+O(1)$, including the maximizers by DENSE §2, put
$$
 W=\frac{L+J}{t}-I=T+\operatorname{diag}\big((d_i-d)/t\big).
$$
Write $z_i$, $2\le i\le n$, for its eigenvalues off the constant direction, on which its eigenvalue is $\rho_n$. Since $\|W-T\|_{\rm op}=O(n^{-1})$ and $T$ has maximum row sum $\rho_n+O(n^{-1})$, all eigenvalues are in $[-\rho_n-O(n^{-1}),\rho_n+O(n^{-1})]$. The trace and squared trace identities give
$$
 \sum_{i=2}^n z_i=-\rho_n,\qquad
 \sum_{i=2}^n z_i^2=\rho_n+O(n^{-1}),
$$
since $\operatorname{tr}T^2=n(n-t)/t^2$ and the diagonal perturbation contributes only $O(n^{-1})$ to $\operatorname{tr}W^2$. Thus for
$$
                    \phi(z)=\log(1+z)-z+z^2/2
$$
the quantity $\log(n^2\tau(G))=\log\det(L+J)$ equals
$$
        n\log t+\log(1+\rho_n)-\tfrac32\rho_n
                  +\sum_{i=2}^n\phi(z_i)+O(n^{-1}).
$$
In particular, the maximizers must match or exceed the score $\sum_{i=2}^n\phi(z_i)$ of any of the following comparison sequences, up to $o(1)$.

## 2. Comparisons at exact edge count

We specify the **complement** of the comparison graph. Put $k=n-t=\rho_n t$ (not necessarily integral).

* When $\rho_n\le1/2$, partition the vertices into three sets of sizes $n/3+O(1)$, with no edges between sets. In each set put a regular graph of degree $k+O(1)$ with all eigenvalues off its constant direction $o(n)$. This is feasible as $k\le n/3$.
* When $\rho_n>1/2$, make a clique of size $k+O(1)$ with no edges to the remaining $t+O(1)$ vertices, choosing the rounding so the remainder is even. In the remainder take a complete graph and **remove** the edges of a regular bipartite graph on two equal parts, of degree $t-k+O(1)$, with operator norm $o(n)$ off the two part-constant directions. This is feasible as $0\le t-k<t/2$. All complement degrees are $k+O(1)$ again.

Here are elementary existence details. For an ordinary graph on $\ell$ vertices, take a cyclic Cayley graph by independently choosing each unordered pair of opposite nonzero steps, ignoring the self-opposite step if any. Use a common probability giving the required expected degree within $O(1)$, clipping at the nearest feasible endpoint if needed. On each nonconstant character the expected eigenvalue is $O(1)$, by the sum of roots of unity. For a bipartite graph with parts of size $\ell$, independently choose translation steps from one part to the other, giving a circulant biadjacency matrix. Its Fourier coefficients on nonconstant characters have expectation zero, and their moduli are the corresponding singular values. In both constructions each coefficient minus its expectation, including the degree, has fourth absolute moment $O(\ell^2)$: in the fourth-power expansion a summand with an index occurring once vanishes, and individual terms are bounded. The union bound over all characters shows that some choice has every discrepancy at most $\ell^{9/10}$, for large $\ell$. Add or remove $O(\ell^{9/10})$ steps (in opposite pairs when required) to achieve the stated degree within $O(1)$, changing all coefficients by $o(\ell)$. All the part sizes here are of order $n$.

The total complement edge count is within $O(n)$ of $\binom n2-m$. Correct it by adding or deleting that many edges with $O(1)$ incidences at each vertex. Indeed, throughout there are $\Omega(n^2)$ pairs of either type, since the limiting edge density in the complement is $\rho/(1+\rho)$. Avoid vertices already used at least $C$ times; for a sufficiently large fixed $C$ the excluded $O(n/C)$ vertices cannot meet all eligible pairs. This keeps all degree errors bounded and changes $T$ by $O(n^{-1})$ in operator norm.

Before these last corrections, the limiting nonzero eigenvalues of $T$ are $\rho,\rho,\rho$ in the first construction. In the second they are $\rho,\rho,1-\rho$: one clique constant, one residual constant, and the residual bipartition contrast, with eigenvalue $(t-k+O(1))/t$. The other eigenvalues tend uniformly to zero. Operator-norm perturbation gives the same statements for the final $W$. Remove the one constant eigenvalue $\rho_n$ and note that the uniformly small remaining eigenvalues contribute $o(1)$ in total to the score, by $\phi(z)=O(|z|^3)$ and the bounded square sum. We have proved that the maximizers satisfy
$$
 \liminf\sum_{i=2}^n \phi(z_i)\ \ge\
 \begin{cases}
     2\phi(\rho),&\rho\le1/2,\\
     \phi(\rho)+\phi(1-\rho),&\rho\ge1/2 .
 \end{cases}                                                    \tag{8}
$$
The two limits agree at $1/2$ even for sequences alternating between constructions.

## 3. A lower bound on the bottom eigenvalue

Pass to a subsequence with $\min_{i\ge2}z_i\to-\beta$, where $0\le\beta\le\rho$ by the trace and the spectral bounds. We claim
$$
                               \beta<7/25 .                     \tag{9}
$$
The derivative $\phi'(z)=z^2/(1+z)$ shows that negative arguments have negative score. For nonnegative $q$, $\psi(q)=\phi(\sqrt q)$ is increasing and convex with $\psi(0)=0$, since $\psi'(q)=\sqrt q/(2+2\sqrt q)$.

Remove one bottom eigenvalue. The remaining positive eigenvalues have square sum at most $\rho-\beta^2+o(1)$, each square at most $\rho^2+o(1)$. For $\rho\le1/2$, convexity gives
$$
 2\phi(\rho)\le \phi(-\beta)+(\rho-\beta^2)\phi(\rho)/\rho^2,
$$
so $\beta^2\le\rho-2\rho^2\le5\sqrt2-7<(7/25)^2$.

For $\rho\ge1/2$, the square budget must exceed $\rho^2$ in the limit: otherwise the score would be at most $\phi(\rho)$ by convexity, contradicting (8). It is at most $2\rho^2$ in the limit. Convexity now bounds the positive contribution by filling one square to $\rho^2$ and putting the rest in one square. Indeed for a finite list with a common cap, transferring mass from the smaller of any two interior entries to the larger until it reaches the cap or the smaller reaches zero does not decrease the sum of $\psi$; the resulting bound is continuous in the budget and the cap, including at cap multiples. Consequently
$$
        \phi(1-\rho)\le \phi(-\beta)
             +\phi\big(\sqrt{\rho(1-\rho)-\beta^2}\big).
$$
If $\beta\ge7/25$, the right side is at most $\phi(-7/25)+\phi(21/50)$ since $1/4-(7/25)^2<(21/50)^2$. This is strictly less than $\phi(1/3)\le\phi(1-\rho)$. For a rational check, with $F_j(x)=\sum_{i=3}^j(-1)^{i+1}x^i/i$,
$$
 \phi(-7/25)+\phi(21/50)
 \le F_7(-7/25)+F_7(21/50)<97/10000
 <98/10000<F_8(1/3)\le\phi(1/3).
$$
This proves (9). As $\|T-W\|_{\rm op}=O(n^{-1})$, we may use $\|H\|_{\rm op}\le25/18+o(1)$.

## 4. A variational exchange with forced outgoing energy

Use the subsequence and notation of DENSE §4, writing $\alpha_n=h/t\to\alpha$, $0<\alpha\le\rho$, and using the normalized inner product $\langle f,g\rangle=f^Tg/t$ with associated norm $\|f\|$. Write $R,B,C,D$ for the indices where $(u_i,v_i)$ respectively equal $(0,1),(1,0),(1,1),(0,0)$, here using $u,v$ for the two columns in DENSE §4. These sets have sizes divided by $t$ tending to $\alpha,\alpha,\rho-\alpha,1-\alpha$, respectively. By (6) and the centering following (7),
$$
  1\ \ge\ \limsup \frac{\langle w,HU\rangle}{\alpha_n},\qquad
  U=2\mathbf1_R+\alpha_n(u+v)-2\alpha_n\mathbf1.
                                                               \tag{10}
$$
Thus $w=(1,-1,0,0)$ and $U=(2-\alpha_n,-\alpha_n,0,-2\alpha_n)$ on the four sets.

Fix $c=5/4$ and polarize with $V=(cw+U)/2$, $Y=(cw-U)/2$:
$$
 c\langle w,HU\rangle=\langle V,HV\rangle-\langle Y,HY\rangle .
$$
Their squared norms tend to $\alpha P/2,\alpha N/2$, where
$$
 P=(c+1)^2+1-\alpha^2,\quad N=(c-1)^2+1-\alpha^2,\quad
 J_0=(c+2-\alpha)^2+(c-\alpha)^2 .
$$
By Cauchy–Schwarz for the positive definite $I+T$,
$$
     \langle V,HV\rangle\ge
            \frac{\|V\|^4}{\|V\|^2+\langle V,TV\rangle}.
$$
To bound the denominator, the near-constant complement degrees give
$$
 \rho_n\|V\|^2-\langle V,TV\rangle
       =\frac1{t^2}\sum_{i<j}A_{ij}(V_i-V_j)^2+o(1).
$$
Each of $R,B$ has at least $(\alpha(\rho-\alpha)+o(1))t^2$ outgoing complement edges, by the degree bound and the size of the set. The values of $V$ are
$$
       \big((c+2-\alpha_n)/2,-(c+\alpha_n)/2,0,-\alpha_n\big).
$$
Charge an outgoing edge of $R$ the squared cost $(c+2-\alpha_n)^2/4$ and one of $B$ the squared cost $(c-\alpha_n)^2/4$. These are valid lower bounds as $c>\alpha_n$. An edge between $R,B$ can pay **both** charges, since its squared difference is the square of the sum of the two absolute values of $V$ there. The normalized energy is therefore at least $\alpha(\rho-\alpha)J_0/4+o(1)$.

Using (9) for the negative term now yields
$$
 \liminf\frac{\langle w,HU\rangle}{\alpha_n}\ \ge\
 \frac{1}{2c}\left[
 \frac{P}{1+\rho-(\rho-\alpha)J_0/(2P)}-\frac{25}{18}N\right].
                                                               \tag{11}
$$
Since $J_0/(2P)=((c+1-\alpha)^2+1)/P\le1$, the denominator is positive and nondecreasing in $\rho$. It suffices to check that the right side is strictly above one at $\rho=2/3$, keeping $\alpha$ fixed. Put $q=2/3-\alpha\in[0,2/3]$. Direct expansion gives
$$
 \begin{aligned}
  &2P^2-\left(2c+\tfrac{25}{18}N\right)
               \left(\tfrac{10}3 P-qJ_0\right)\\
  &\quad=\frac{130249}{559872}+\frac{81137}{20736}q+
       \frac{344599}{7776}q^2+
       q^3\left(\frac{1273}{81}-\frac{139}{18}q-\frac{25}{9}q^2\right)>0.
 \end{aligned}
$$
Even the parenthesis is positive for $0\le q\le1$. This proves the strict inequality and contradicts (10), completing the proof.
