# Sharp relaxation for the Aldous linear-polymer chain

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r291.md)

Proposed proof. The review is internal, not peer review or formal verification.

## Scope and result

This concerns the **specific** model on pp. 1–4 of [Aldous's notes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf) linked from his [2012 open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html), not general coagulation-fragmentation kernels. Split any cluster of size $j$ at each of its $j-1$ internal bonds at rate $\beta>0$ per bond. Merge each unordered pair of clusters at rate $2/n$. The state records only the multiset of cluster sizes, of total size $n\ge2$.

Let $\lambda_n(\beta)$ be the spectral gap, reciprocal to the continuous-time relaxation time. Put $\Lambda=\sqrt{\beta^2+4\beta}$. Then
$$
\boxed{\quad \max\{\beta+2/n,\Lambda-6/n\}
  \le \lambda_n(\beta)\le \Lambda+2/n .\quad}
\tag{1}
$$
In particular $\lambda_n(\beta)\sim\Lambda$ whenever $n^2\beta\to\infty$, including changing $\beta$. For $\beta\sim b/n$ with fixed $b>0$, the relaxation time is
$$
\sim \frac{\sqrt n}{2\sqrt b}.
$$
This confirms the suggested relaxation order in the remarks on p. 4 of the notes, where the bounds have orders $\sqrt n$ and $n$. We also describe the smaller-scale crossover $n^2\beta\to b\in[0,\infty)$. These statements concern relaxation. A separate [companion](MIXING.md) gives the worst-start total-variation mixing order, uniformly for $n\ge2$ and $\beta>0$:
$$
 t_{\rm mix}(1/4)\asymp \frac{\log(2+n\mu)}{\nu+1/n},
 \qquad \mu=(\Lambda-\beta)/2,\quad \nu=(\Lambda+\beta)/2.
$$
In particular this is $\Theta(\sqrt n\log n)$ at $\beta\sim b/n$, $b>0$ fixed. Neither a leading mixing constant nor cutoff is claimed.

The count-chain spectral-gap equality used here was already **stated** for a family containing this model by [Granovsky and Erlihson, p. 26, “Spectral gap”](https://arxiv.org/pdf/0711.0503#page=26); their parameters are $a=0$, $b=2/n$, $\phi(1,1)=\beta$. Their displayed two-sided estimate on p. 27 specializes to $\beta+2/n$ and $\beta+2(n-1)/n$. Their formula (2.43) is formulated for particular initial distributions. For clarity we prove the equality below for the full generator on size multisets, without any initial-law restriction. Our primary claim here is the **uniform sharp estimate and its consequences**, not priority for the equality or the one-dimensional positive-vector comparison method.

## 1. Count gradient

Write $Q$ for the generator of the cluster count $s=1,\ldots,n$:
$$
b_s=\beta(n-s),\qquad d_s=s(s-1)/n
$$
are its upward and downward rates. Indeed the total number of bonds is $n-s$ and there are $\binom{s}{2}$ possible mergers. Its spectral gap $\lambda$ is the smallest eigenvalue of $-A$ on $r=1,\ldots,n-1$, where
$$
(Ah)_r=\beta(n-r-1)(h_{r+1}-h_r)
 +\frac{r(r-1)}n(h_{r-1}-h_r)
 -(\beta+2r/n)h_r .
\tag{2}
$$
Throughout, omit terms of rate zero at endpoints. To see the assertion, the difference map $(Df)_r=f(r+1)-f(r)$ satisfies $DQ=AD$, and it identifies functions modulo constants with the whole gradient space. The off-diagonal entries of $A$ are nonnegative, irreducibly so (the singleton case is immediate). Its top eigenvalue $-\lambda$ has a positive eigenvector $h$, by Perron–Frobenius after shifting by a sufficiently large scalar.

We will use
$$
h_r\ge h_{r+1}\ge h_r/2,\qquad 1\le r<n-1.
\tag{3}
$$
Indeed $e^{tA}$ preserves the cone given by these inequalities and nonnegativity. At a face $h_r=h_{r+1}$, the derivative of $h_r-h_{r+1}$ is nonnegative by the neighboring inequalities and the increasing killing rate. At $h_{r+1}=h_r/2$, the derivative of $h_{r+1}-h_r/2$ is at least
$$
h_r\left[
\frac{\beta(n-r-1)-\beta(n-r-2)}4
+\frac{r(r+1)-r(r-1)}{2n}-\frac1n
\right]
=h_r\big(\beta/4+(r-1)/n\big).
$$
Here $h_{r+2}\ge h_r/4$, $h_{r-1}\le2h_r$ wherever needed. Nonnegative-coordinate faces are immediate. For a finite polyhedral cone these face checks suffice: intersect with the unit-sum hyperplane to obtain finitely many generating vertices, and take a single small $\epsilon>0$ so $I+\epsilon A$ preserves each inequality on all those vertices. The same holds for all smaller steps, hence for the exponential by iteration. Applying the exponential to a strictly positive constant vector and normalizing at large time gives (3) by Perron–Frobenius.

## 2. A reversible lift, not a pathwise lumping

As in Aldous’s notes, use the nonempty sets $S$ of marked edges of an $n$-cycle (equivalently, cyclic cut positions). At size $s$ add each unmarked position at rate $\beta$ and remove each marked position at rate $(s-1)/n$. Denote this generator by $L$. It is reversible with weight $(\beta n)^s/(s-1)!$ for each individual set. Let $\Phi(S)$ record the multiset of lengths of the $s$ cyclic gaps, counting one full gap of length $n$ for a single mark.

At stationarity, conditional on gap multiset, the cyclic ordering of the gaps is uniform in the following precise sense. Mark one of the $s$ cuts uniformly as root and read clockwise. Each rooted composition with the specified parts and each choice of root position determine one rooted configuration. The law of the resulting ordered tuple is therefore that of a uniformly shuffled multiset. The pushforward weight is proportional to $(\beta n)^s/\prod_j m_j!$, since there are $n(s-1)!/\prod_j m_j!$ cut sets with multiplicities $m_j$.

Adding a mark splits at each internal bond at rate $\beta$. For $s\ge2$ each unordered pair of distinct gap occurrences has expected number $2/(s-1)$ of separating marks joining it upon removal, by the random cyclic order (two separating marks if $s=2$). Multiplying by $(s-1)/n$ gives $2/n$ per unordered pair. Thus conditional averaging of the jump rates at stationarity gives exactly the desired size-multiset generator, which is consequently reversible. In particular the stationary variance and Dirichlet form of any multiset function equal those of its lift by $\Phi$. We do **not** assert that the projected sample path is Markov or that the cut generator preserves the space of multiset functions. Each such lifted function is invariant under cyclic rotation.

## 3. The Boolean harmonic sectors

We include the linear algebra. Let $V_s$ be real functions on the $s$-subsets of an $n$-set with counting inner product. On the full Boolean lattice let $U:V_s\to V_{s+1}$ sum over immediate subsets, and $D=U^*$ sum over immediate supersets (this notation is local to this section). Counting paths gives
$$
DU-UD=(n-2s)I\quad\text{on }V_s.
$$
For $k\le n/2$ put $H_k=\ker(D:V_k\to V_{k-1})$, taking $H_0=V_0$. The norm identity from the commutator gives injectivity of $U$ for $s<n/2$, whence $\dim H_k=\binom nk-\binom n{k-1}$. For $w\in H_k$ set
$$
w_s(S)=\sum_{\substack{T\subseteq S\\|T|=k}}w(T)
=\frac{U^{s-k}w}{(s-k)!},\qquad s\ge k .
$$
The commutator gives
$$
D w_{s+1}=(n-s-k)w_s,\qquad U w_{s-1}=(s-k)w_s .
$$
In particular the nonzero layers for a nonzero $w$ are $k\le s\le n-k$, by taking norms or iterating the first identity. For different $k$ the layer spaces are orthogonal, by moving powers of $U$ across the inner product until $D$ kills a harmonic vector. Their dimensions sum to $\binom ns$ on every layer. This proves an orthogonal decomposition also for the reversible cut measure, which is constant on each retained layer.

The $k=0$ sector of $L$, restricted to nonempty sets, is exactly $Q$. For $k\ge1$ a function $g_s w_s(S)$ evolves by the matrix
$$
(L_k g)_s=\beta(n-s-k)(g_{s+1}-g_s)
 +\frac{(s-1)(s-k)}n(g_{s-1}-g_s)
 -k\big(\beta+(s-1)/n\big)g_s
\tag{4}
$$
on $s=k,\ldots,n-k$, by the two incidence identities. The vanished layers receive zero as well, by harmonicity and the endpoint identities. The sector $k=1$ is orthogonal to every cyclically invariant function: a zero-sum vector on singletons has zero average over cyclic rotations and the incidence maps commute with rotations.

For $k\ge2$, use $g_s=h_{s-1}$, with $h$ from §1 and $r=s-1$. Subtract (2) from (4) with negative signs and divide by $h_r$:
$$
\frac{(-L_k g)_s}{g_s}-\lambda
=\beta\left(k\frac{h_{r+1}}{h_r}-1\right)
+\frac{(k-2)r}{n}\left(\frac{h_{r-1}}{h_r}-1\right)
+\frac{(k-2)r}{n}.
\tag{5}
$$
If $r=1$ then $k=2$; in that case the coefficient of the backward difference is zero, so that term is omitted. By (3) all remaining terms are nonnegative. Pairing with a positive left eigenvector of $L_k$ for its largest eigenvalue shows that the smallest eigenvalue of $-L_k$ is at least $\lambda$.

Consequently any cyclically invariant function orthogonal to constants has Rayleigh quotient at least $\lambda$. By §2 this gives the same lower bound for the multiset gap. The reverse bound follows by testing a function of cluster count, so
$$
\lambda_n(\beta)=\lambda.
$$

## 4. Uniform finite-size control

For any positive test vector $u$, the smallest and largest component ratios $(-Au)_r/u_r$ bound $\lambda$ from below and above, again by the positive left eigenvector. The constant test gives $\lambda\ge\beta+2/n$. Put
$$
\mu=(\Lambda-\beta)/2,\qquad
\nu=(\Lambda+\beta)/2,\qquad H=n\nu.
$$
Thus $\mu\nu=\beta$, $\nu-\mu=\beta$ and $0<\mu<1$. Use
$$
u_r=\frac1{(r+H)(r+H+1)}.
$$
Since $n\beta(n-r)-r^2=(n\mu-r)(r+H)$, direct subtraction gives
$$
\begin{aligned}
n\left(\frac{(-Au)_r}{u_r}-\Lambda\right)
&=n\beta+2r+\frac{2n\beta(n-r-1)}{r+H+2}
-\frac{2r(r-1)}{r+H-1}-n\Lambda\\
&=-\frac{2n\beta}{r+H+2}
-\frac{4n\beta(n-r)}{(r+H)(r+H+2)}
+\frac{2rH}{(r+H)(r+H-1)} .
\end{aligned}
$$
The negative terms have absolute values at most $2\mu$ and $4\mu/\nu$, respectively, so sum to at least $-6$. The last is between $0$ and $2$ since $r+H-1\ge H$. This proves (1).

## 5. The window $n^2\beta\to b$

If $n^2\beta\to0$, then $n\lambda_n\to2$ by the constant-vector lower bound and the upper bound from the first diagonal entry of $-nA$, namely $2+n\beta(n-1)$. For $n^2\beta\to b\in(0,\infty)$ put
$$
w_r=\frac{b^{r-1}}{r!(r-1)!},\qquad
\gamma(b)=\inf_{f}
\frac{\displaystyle\sum_{r\ge1} w_r
 \big(b(f_{r+1}-f_r)^2+2r f_r^2\big)}
{\displaystyle\sum_{r\ge1}w_r f_r^2},
\tag{6}
$$
over nonzero finite-support vectors. Then $n\lambda_n\to\gamma(b)$. Indeed the upward rates of $nA$ are $q_{n,r}=n\beta(n-r-1)$, the downward rates $r(r-1)$ and the killing is $n\beta+2r$. The reversible weights for these off-diagonals, normalized at $r=1$, are
$$
w_{n,r}=\frac{\prod_{i=1}^{r-1}q_{n,i}}{r!(r-1)!}
\quad(1\le r<n).
$$
They converge pointwise to $w_r$ and are dominated by the same form with a fixed larger parameter replacing $b$. The finite-dimensional Rayleigh quotient has the form (6) with these weights, $q_{n,r}$ in place of $b$ and killing $n\beta+2r$. Finite-support tests give the upper limit. For the lower limit normalize minimizers by $h_1=1$; (3) bounds all their entries by one. Along a subsequence realizing the lower limit take further pointwise limits and apply dominated convergence to numerator and denominator, extending by zero past the finite interval. The limiting vector has first entry one and can be truncated to finite support with convergence of both sums, by the factorial bound. This proves the matching lower limit.

Thus the scale $\beta\asymp n^{-2}$ separates a relaxation time asymptotic to $n/2$ for smaller $\beta$ from the uniform equivalent in (1) for larger $\beta$. The case $\beta\sim b/n$ singled out by Aldous is well inside the latter regime.

## Numerical cross-check

Run `python3 check-small-gaps.py` with NumPy to compare the full partition generator and count-gradient gap directly for 105 small instances. These are floating-point diagnostics; the proof above does not use them.

## Reviewed companion from the December campaign

Proof checked: incumbent R291 §1 strictly increasing gap eigenfunction and §3 polymer-count gap equality; signed mass generating polynomial has negative interior by covariance, satisfies derived ODE. Exponential conjugacy produces positive weighted Dirichlet ground state; density and Hardy bound justify Rayleigh formula. Extra constant contributes at most b²/(16n²), exact convergence, Lipschitz and concavity. Incumbent §5 already gives limiting infinite Jacobi chain and known crossover; new exact finite-n Sturm–Liouville representation and nonasymptotic error only. See [aldous-fill-polymer-coagfrag-sturm-crossover](supporting/aldous-fill-polymer-coagfrag-sturm-crossover.md).
