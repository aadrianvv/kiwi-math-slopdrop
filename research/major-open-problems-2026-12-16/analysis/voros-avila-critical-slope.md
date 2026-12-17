# Critical-slope existence for exact phase quantization

**Research manuscript, 17 December 2026. Independent proof audit passed. Companion to the [supercritical sharp target gate](voros-avila-sharp-target-gate.md).** This treats existence in the remaining critical regime, with a sharp universal lower growth bound; it does not claim critical uniqueness.

Let \(0<\alpha<\pi\), \(\beta=\pi-\alpha\), and \(\psi(v)=\arg(1-e^{-i\alpha}v)\) on the continuous branch with \(\psi(0)=0\), \(0\le\psi(v)<\beta\). For \(Q_i=\beta i+O(1)\), the equations
\[
  \sum_{j\ge1}\psi(E_i/E_j)=Q_i\quad(i\ge1),\qquad E_i>0,\quad
  \sum_j E_j^{-1}<\infty                                      \tag{Q}
\]
have a solution **if and only if**
\[
      \sum_{i\in S}Q_i>\beta |S|^2/2
        \quad\text{for every nonempty finite set }S.          \tag{G}
\]
After putting the targets in nondecreasing order and rescaling so \(E_1=1\), every solution has \(\#\{i:\log E_i\le t\}\le C(t+1)^2\) for \(t\ge0\), where \(C\) depends on the bound for \(Q_i-\beta i\) and on \(\alpha\). This universal exponent is sharp: the sequence \(E_i=e^{a\sqrt i}\), \(a>0\), generates critical-slope targets \(Q_i=\beta i+O(1)\). Equivalently, no fixed point can have logs growing more slowly than a constant times \(\sqrt i\) in the sorted indexing. No critical asymptotic formula or uniqueness is asserted.

Together with the companion's \(L>\beta\) result and the simple obstruction at \(L<\beta\), the theorem gives the existence criterion at every slope \(Q_i=Li+O(1)\), with uniqueness and a power law proved only for \(L>\beta\). The original [Avila fixed-point theorem](https://webusers.imj-prg.fr/~artur.avila/exactquantization.pdf) has unnormalized slope \(L=\pi>\beta\), so this is a genuinely separate boundary, not a purported consequence of its contraction estimates.

## 1. Ordering and a finite critical packet

Put \(p(t)=\psi(e^t)\), a strictly increasing function with \(p(t)+p(-t)=\beta\) and \(p(0)=\beta/2\). The necessity of (G) follows by adding the phases indexed by \(S\): their internal pair sum and diagonal total are \(\beta|S|^2/2\), and all external terms are positive. Since \(Q_i\to\infty\), we may sort its values in nondecreasing order (tie labels can be kept in either order) and later undo that reassignment. The rearranged sequence is still \(\beta i+O(1)\), because its count of labels with \(Q_i\le t\) is \(t/\beta+O(1)\) as \(t\to\infty\), by the original target bound. For sorted targets (G) is exactly the strict prefix inequalities. Set
\[
  d_i=Q_i-\beta(i-\tfrac12),\qquad
  D_m=\sum_{i\le m} d_i,\qquad 0<D_m\le Bm.                   \tag{1}
\]
A positive constant \(B\) can be selected to dominate the uniform absolute bound on the \(d_i\).

For each \(n\), keep the first \(n\) targets and append \(M=\lceil K\sqrt n\rceil\) identical targets
\[
                  q=\beta(n+M/2)-D_n/M .
\tag{2}
\]
Choose \(K\) sufficiently large depending only on \(B,\beta\) that \(q>Q_n\) for all \(n\); indeed the difference is at least \(\beta M/2-Bn/M-B+\beta/2\), positive for all \(n\ge1\) if \(\beta K/2-B/K\) is large enough. Thus the enlarged target list stays nondecreasing. Its total is \(\beta(n+M)^2/2\), and the surplus of the prefix of length \(n+j\), \(0\le j\le M\), over the parabola \(\beta(n+j)^2/2\) is
\[
              D_n(1-j/M)+(\beta/2)j(M-j).                    \tag{3}
\]
This is strictly positive at every proper new prefix \(j<M\), and zero at \(j=M\). All original proper prefixes are strict by (1). Moreover every prefix surplus in this finite enlarged system lies in \([0,C_0 m]\) for its prefix length \(m\), with \(C_0\) uniform in \(n\): the added surplus is at most \(Bn+\beta M^2/8=O(n)\).

The finite convex argument of the companion, repeated here for clarity, solves these exact finite targets. If the total length is \(N=n+M\) and the target vector is \(q_i\), set \(h(t)=\int_0^t[p(u)-\beta/2]\,du\). This is even strictly convex and differs from \((\beta/2)|t|\) by a bounded amount. Minimize
\[
     \sum_{i<j}h(x_i-x_j)-\sum_i(q_i-N\beta/2)x_i
\quad\text{on }\sum_i x_i=0.
\]
If one sorts the \(x_i\) and considers the gap after the smallest \(k\) coordinates with index set \(S_k\), the homogeneous recession expression has coefficient \(q(S_k)-\beta k^2/2>0\) multiplying that gap. This follows by adding the pair coefficient \((\beta/2)k(N-k)\) to the linear coefficient \(q(S_k)-N\beta k/2\), using the exact total. All proper subsets are strict because the targets are ordered and their prefixes strict. Thus the objective is coercive on the hyperplane, strictly convex there, and at its minimum the exact finite phase equations \(\sum_j p(x_i-x_j)=q_i\) hold. They force the \(x_i\) to be in the same nondecreasing order as \(q_i\), since their common finite-profile phase function is strictly increasing on \(\mathbb R\). Translate so \(x_1=0\). Denote this finite ordered vector by \(x^{(n)}\).

## 2. Uniform tail bound and no escape of fixed coordinates

For any finite ordered vector just obtained and \(m<N\), add the phase equations of its first \(m\) entries. We get
\[
   \sum_{i\le m<j}p(x_i^{(n)}-x_j^{(n)})
       =\sum_{i\le m} q_i-\beta m^2/2\le C_0 m.              \tag{4}
\]
For \(m\le n\) this equals the fixed number \(D_m\) of (1). Consider any \(t\ge0\) and set \(K_n(t)=\#\{i:x_i^{(n)}\le t\}\). Split \([0,t]\) into consecutive half-open unit bins (with a final bin including \(t\), even if it is a singleton). If one bin contains \(b\ge2\) entries, take the cut through its median by labels, which gives \(\lfloor b/2\rfloor\) bin entries on the left and \(\lceil b/2\rceil\) on the right, with cut index at most \(K_n(t)\). All these cross differences are at least \(-1\), so (4) bounds \(p(-1)\lfloor b/2\rfloor\lceil b/2\rceil\le C_0 K_n(t)\). It follows that every bin, including those with at most one entry, has count \(\le C_1\sqrt{K_n(t)}\) (recall \(x_1^{(n)}=0\)). There are at most \(\lfloor t\rfloor+1\) bins. Therefore
\[
   K_n(t)\le C_2(1+t)^2,\qquad
   x_j^{(n)}\ge c_2\sqrt j-1                                  \tag{5}
\]
with uniform constants. Summing over the same unit bins gives, for \(T\ge0\),
\[
             \sum_{x_j^{(n)}\ge T}e^{-x_j^{(n)}}
                \le C_3(T+1)^2 e^{-T}.                       \tag{6}
\]
For example, the bin \([T+\ell,T+\ell+1)\) has at most \(C_2(T+\ell+2)^2\) entries by (5), and then sum the geometric bound.

For fixed \(i\) and all \(n\ge i\), positivity of \(D_i\) and \(p(u)\le C_4 e^u\) for \(u\le0\) give by (4) and (6)
\[
 \begin{split}
  0<D_i
     &\le C_4 i\, e^{x_i^{(n)}}\sum_{j>i}e^{-x_j^{(n)}}\\
     &\le C_5 i\, e^{x_i^{(n)}}(1+x_{i+1}^{(n)})^2 e^{-x_{i+1}^{(n)}} .
 \end{split}                                                \tag{7}
\]
Since \(x_1^{(n)}=0\), induction over the fixed coordinate \(i\) now bounds each \(x_i^{(n)}\) above uniformly; otherwise the next-coordinate upper bound in (7) would tend to zero. Values are nonnegative by ordering. Diagonal subselection as \(n\to\infty\) gives finite limits \(x_i\) for all coordinates. The lower bound (5) gives summable \(\sum_i e^{-x_i}\). For each fixed \(i\), the summands in its finite phase equation are bounded for large \(j\) by \(C_4 e^{x_i^{(n)}} e^{-x_j^{(n)}}\le C_i e^{-c_2\sqrt j}\), so passing to the limit (treating entries beyond the finite length as absent) gives \(\sum_j p(x_i-x_j)=Q_i\). This proves existence with \(E_i=e^{x_i}\). Undo the original sorting if necessary.

The universal counting bound applies to any solution as well: after sorting by the common strictly increasing phase and normalizing the first log to zero, its exact cut sums are \(D_m\), finite and bounded by \(Bm\). The identical finite-bin median argument gives (5) for its count.

## 3. Sharpness of the universal log exponent

Let \(x_i=a\sqrt i\), \(a>0\), and define \(Q_i=\sum_j p(x_i-x_j)\). The reciprocal sum is finite, and the targets are increasing. Write \(\varphi(u)=p(-a u)\) for \(u\ge0\); it is decreasing and exponentially decaying. Pair symmetry gives
\[
  Q_i-\beta(i-\tfrac12)
       =\sum_{j>i}\varphi(\sqrt j-\sqrt i)
        -\sum_{j<i}\varphi(\sqrt i-\sqrt j) .
\tag{8}
\]
Each sum differs by a bounded amount from the respective integral over \([i,\infty)\) and \([0,i]\) in the variable \(j\), by monotone Riemann sum comparison (including or removing one endpoint changes the result by at most \(\varphi(0)\)). In the integrals let \(u=|\sqrt j-\sqrt i|\). Their difference is
\[
   \int_0^\infty2(\sqrt i+u)\varphi(u)\,du
      -\int_0^{\sqrt i}2(\sqrt i-u)\varphi(u)\,du
   =4\int_0^{\sqrt i}u\varphi(u)\,du
      +2\int_{\sqrt i}^\infty(\sqrt i+u)\varphi(u)\,du ,
\]
uniformly bounded by a constant times \(\int_0^\infty u\varphi(u)\,du<\infty\). This proves \(Q_i=\beta i+O(1)\). After shifting the first log to zero, the number of labels below log level \(t\) is asymptotic to \(t^2/a^2\). Therefore the exponent in the universal bound cannot be decreased.

**Remaining scope:** no claim of uniqueness at critical slope, nor of a universal exact count beyond the quadratic bound. The proof uses the finite convex packet from the companion but a different, cut-based compactness mechanism for the infinite tail.
