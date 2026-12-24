# Elliptic tests for uniform doubling: a ratio maximal argument

**Scope and status.** Under the same Ollivier hypotheses as the [terminal-variation criterion](doubling-terminal-criterion.md), we give **equivalences**, not the missing uniform inequality. The restriction to a regularized family there can be removed on the elliptic side. The estimates in the doubling-to-elliptic direction use the heat estimates proved under curvature in the [quadratic power Harnack companion](doubling-quadratic-power.md), not doubling alone.

Let the class consist of connected simple graphs, \(1\le m(x)=\deg x\le D\), with nonnegative half-lazy Ollivier curvature. Write \(P\) for simple random walk, \(L=P-I,\ P_t=e^{tL}\), \(p_t(x,z)=P_t(x,z)/m(z)\), \(V_x(r)=m(B(x,r))\), \(\Gamma g(x)=\tfrac12\sum_yP(x,y)|g(y)-g(x)|^2\). Put
\[
  \mathcal V(h)=\sum_{x,y} m(x)P(x,y)|h(y)-h(x)|,\qquad
  \|h\|_1=\sum_x m(x)|h(x)|.
\]
Thus the variation counts both orientations of an edge. Constants may depend on D, on the input bound in a given implication, and on indicated exponents, but not on the root, function or graph.

**Theorem.** On such a class, the following uniform assertions are equivalent:

1. Volume doubling: \(V_o(2R)\le C V_o(R)\) for every \(o,\ R\ge1\).
2. For all signed \(h\in\ell^1(m)\),
   \[
          \mathcal V(h)^2\ \le\ C \|h\|_1\|Lh\|_1.                      \tag{A}
   \]
   Equivalently one can require (A) just for nonnegative h, even just for nonnegative finitely supported h.
3. For one fixed \(b>1\), and every strictly positive \(h\in\ell^1(m)\),
   \[
       \sum_x m(x)h(x)\,\Gamma(\log h)(x)^b
           \ \le\ C_b\sum_x m(x)h(x)\left|\frac{Lh(x)}{h(x)}\right|^b. \tag{B}
   \]
   Equivalently require (B) for **all** fixed \(b>1\), with constants allowed to depend on b.

Neither (A) nor (B) needs any restriction on the size of neighboring ratios. The case \(b=3\) of (B) concerns the quantity studied under a **different** curvature assumption in [Ding–Liu–Zhou, Proposition 4.2](https://arxiv.org/pdf/2611.02010#page=14). Their statement uses small log increments, a shifted Laplacian, and Bakry–Émery curvature. Here the genuinely open implication is from Ollivier curvature **alone** to any one of these assertions.

## 1. Two elementary directions

Assume doubling. The terminal-variation criterion gives \(\mathcal V(p_t(o,\cdot))\le C/\sqrt t\) for \(t\ge1\), and \(\mathcal V(g)\le2\|g\|_1\) gives the bound at shorter times. By reversibility, superposition and the triangle inequality,
\(\mathcal V(P_t h)\le C t^{-1/2}\|h\|_1\). Use
\[
                 h=P_t h-\int_0^t P_s Lh\,ds.
\]
It follows that \(\mathcal V(h)\le C t^{-1/2}\|h\|_1+2C\sqrt t\|Lh\|_1\) for every \(t>0\). Optimizing gives (A), including by limits if \(Lh=0\).

To see that either nonnegative (A) or (B) suffices, choose an integer \(k\ge2\), also \(k>b-1\) if using (B), and let w be the normalized probability density proportional to \(s^k(1-s)^k\) on \([0,1]\). Set \(v(s)=c\,w(s)/s\), with c the normalizing constant. Put
\[
 U(T)=\int_0^1 v(s)P_{sT}\,ds,\quad
 W(T)=\int_0^1 w(s)P_{sT}\,ds,\quad h=W(T)\mathbf1_{\{o\}}/m(o).
\]
Then \(h>0,\ \|h\|_1=1,\ \|Lh\|_1\le\|w'\|_1/T\) by integration by parts, and
\[
 \sum m h\left|\frac{Lh}{h}\right|^b
       \le T^{-b}\int_0^1 |w'|^b w^{1-b}\,ds\lesssim_b T^{-b}
\]
in case (B), by conditional Jensen. The endpoint powers in the integrand are \(k-b>-1\). Hence \(\mathcal V(h)\le C/\sqrt T\) follows from (A), or from (B) by the inequality
\[
 |u-v|\le \tfrac12(u+v)|\log u-\log v|
                  \quad(u,v>0)
\]
and Hölder with the probability weights \(m(x)h(x)P(x,y)\), using reversibility to symmetrize. Nonnegative finite-support (A) extends to arbitrary nonnegative \(\ell^1\) input by truncation, since \(\mathcal V\) and L are continuous in that norm.

Now \(\partial_T U(T)=c L W(T)\), so a bounded 1-Lipschitz f satisfies
\[
 |\partial_T U(T)f(o)|=c|\langle h,Lf\rangle_m|
                           \le(c/2)\mathcal V(h)\le C/\sqrt T.
\]
Integrate from zero and take increasing bounded distance truncations. As in §1 of the terminal-variation criterion, this gives \(P_t d(o,\cdot)(o)\lesssim\sqrt T\) for some \(t\in[T/3,2T/3]\), since v assigns fixed positive mass to the middle third. Use \(T\) a sufficiently small fixed multiple of \(R^2\) to get heat probability at least \(1/2\) on \(B(o,R)\), compare to every root in \(B(o,2R)\) by same-time power Harnack, and integrate against m to obtain doubling.

## 2. Under doubling: a time-shifted positive kernel bound

To prove (B) under doubling we first show there are fixed \(A\ge2,\ C\) such that for \(t\ge4\), all \(x\sim y\), and all z,
\[
       |p_t(y,z)-p_t(x,z)|\le C t^{-1/2}p_{At}(x,z).              \tag{1}
\]
We include the far-range argument because a Gaussian estimate at all distances is not appropriate for a continuous-time jump process.

With \(d=d(x,z)\) one has
\[
 \begin{split}
 p_t(x,z)&\le C V_x(\sqrt t)^{-1}\exp[-a\min(d^2/t,d)]
                                      &&(t\ge2),\\
 p_u(x,z)&\ge c V_x(\sqrt u)^{-1}\exp[-B d^2/u]
                                      &&(u\ge16,\ d\le u/16).
 \end{split}                                                       \tag{2}
\]
Here are details. In the proof of (6) in the terminal-variation criterion replace the exponential Markov parameter \(1/\sqrt t\) by \(\min(1,d'/2t)\) for distance \(d'\) between the two sets. Since \(\cosh\lambda-1\le\lambda^2\) for \(0\le\lambda\le1\), this gives \(2\exp[-\tfrac14\min((d')^2/t,d')]\) for the Poissonized one-dimensional tail. The same Harnack averaging on annuli with indices \(j\ge2\) now gives \(C\exp[-c\min(j^2,j\sqrt t)]\) after absorbing a polynomial in j, uniformly for \(t\ge1\). Its tail sum starting at \(j_0\) satisfies the same form with adjusted constants: reserve half the exponent for summability using \(\min(j^2,j\sqrt t)\ge j\) for \(j\ge1\). Interpolating with the same \(L^4\) estimate gives
\[
 \|\mathbf1_{\{d(x,\cdot)\ge R\}}p_t(x,\cdot)\|_2
       \le C V_x(\sqrt t)^{-1/2} \exp[-c\min(R^2/t,R)] .
\]
The semigroup \(L^2\) pairing at time \(t/2\), splitting at distance \(d/2\) from one of the roots as there, proves the first line of (2). The polynomial ratio of the two ball volumes is absorbed in the exponent.

For a lower bound first take \(u\ge2,\ d\le\sqrt u\). By the annular tails, at least \(3/4\) of the time-\(u/2\) law from x lies in \(B(x,K\sqrt u)\) for some fixed K. The subset E of this ball where \(p_{u/2}(x,\cdot)\ge c_0/V_x(\sqrt u)\) has probability at least \(1/2\) by doubling for small \(c_0>0\). Power Harnack gives \(P_{u/2}\mathbf1_E(z)\ge c_1>0\), proving \(p_u(x,z)\ge c/V_x(\sqrt u)\).

When \(u\ge16,\ \sqrt u<d\le u/16\), take \(n=\lceil16d^2/u\rceil\), lag \(l=u/n\ge8\) since \(n\le u/16+1\le u/8\). Split a shortest path into n parts of lengths at most \(d/n+1\le\sqrt l/4+1\). Restrict the semigroup integration at each intermediate path vertex to the ball of radius \(\sqrt l/8\) about it. Consecutive integration points are within \(\sqrt l\). In each near-diagonal lower bound the relevant \(V_v(\sqrt l)\) is at most a constant times the \(\sqrt l\)-ball volume about the corresponding path vertex, by inclusion and doubling. Intermediate integration masses cancel those denominators up to a constant per step, since the \(\sqrt l/8\)-balls have comparable mass (doubling below radius one follows from the degree bound). The initial denominator \(V_x(\sqrt l)\) is at most \(V_x(\sqrt u)\). This proves the second line of (2).

For \(t\ge4\), the exponent-two starting-point heat gradient applied to \(p_{t/2}(z,\cdot)\) now gives
\[
 |p_t(y,z)-p_t(x,z)|\le
 C t^{-1/2}\big(\|p_{t/2}(z,\cdot)\|_\infty p_t(x,z)\big)^{1/2}
 \le \frac{C t^{-1/2}}{V_x(\sqrt t)}\exp[-a_1\min(d^2/t,d)]
\]
by (2) and doubling, with \(a_1>0\) fixed. Choose
\(\eta=\min(1/16,a_1/(2(B+1)))\).
For any fixed sufficiently large A, the lower bound (2) at \(u=At\) proves (1) throughout \(d\le\eta A t\): indeed
\[
         B d^2/(At)\le a_1\min(d^2/t,d)
\]
when \(A\ge B/a_1\), and \(V_x(\sqrt{At})\le C_A V_x(\sqrt t)\).

For \(d>\eta A t\), take A so large that \(\eta A\ge4\) and \(\log(A/D)\ge2/\eta\). The jump-count upper and prescribed shortest-path lower estimates yield
\[
 \frac{|p_t(y,z)-p_t(x,z)|}{p_{At}(x,z)}
 \le \frac{4 e^{-t}t^{d-1}/(d-1)!}
          { e^{-At}(At)^d D^{-d}/d!}
 \le 4(d/t)e^{-d/\eta}\le C t^{-1/2}.
\]
Here the two upper tails each start no earlier than jump \(d-1\), with successive term ratios at most \(t/d\), and the factor \(m(z)^{-1}\) cancels. This finishes (1).

For \(0<s<4\) we will also use
\[
            |P_s f(y)-P_s f(x)|\le C_D P_{s+1}|f|(x).              \tag{3}
\]
The one-unit heat kernel assigns x at least \(e^{-1}\) and y at least \(e^{-1}/D\) from x, proving (3) by the semigroup property.

## 3. The heat ratio maximal estimate

Normalize \(\|h\|_1=1\), \(h>0\), and put \(\mu=hm\). For \(a\ge0\) integrable under \(\mu\), write
\[
       M_h a(x)=\sup_{u>0}
           \frac{\int_0^u P_s(ha)(x)\,ds}
                {\int_0^u P_s h(x)\,ds}.
\]
For \(b>1\),
\[
            \|M_h a\|_{L^b(\mu)}
                  \le\frac{b}{b-1}\|a\|_{L^b(\mu)}.                \tag{4}
\]
This is the Hopf maximal argument, included to specify the varying density and to avoid a regularity assumption on the weight.

For \(F\in\ell^1(m)\) set \(S_u=\int_0^u P_s F\,ds\). On the grid of step r let \(U=\max(0,S_r,\ldots,S_{nr})\) and \(E=\{U>0\}\). On E, \(U\le S_r+P_r U\) by positivity. Since U is nonnegative integrable and zero off E, invariance gives \(\sum_E m S_r\ge0\). First let n tend to infinity. Then use \(r=2^{-j}\downarrow0\), divide by r, and use \(S_r/r\to F\) in \(\ell^1(m)\). The infinite-grid sets increase to \(\{\sup_{u>0} S_u>0\}\) by continuity, so the integral of F over that set is nonnegative. Taking \(F=h(a-\lambda)\) gives
\[
             \lambda\mu\{M_h a>\lambda\}
                  \le \int_{\{M_h a>\lambda\}} a\,d\mu .
\]
Multiply by \(b\lambda^{b-2}\), integrate from zero to a finite cutoff, use Hölder on the resulting truncated moments, and send the cutoff to infinity. This proves (4).

## 4. From kernel gradients to the integrated logarithmic estimate

Let \(a=|Lh|/h\), and at x put \(R=M_h a(x)\). We can assume \(a\in L^b(\mu)\), so R is finite everywhere by (4) and positivity of every atom. For every \(u>0\) with \(uR\le1/2\),
\[
 \sup_{0\le v\le u}P_v h(x)\le 2h(x),\qquad
       \int_0^u P_s|Lh|(x)\,ds\le2R u h(x).                       \tag{5}
\]
Indeed the first supremum is at most \(h(x)\) plus the integral on the left of the second inequality. That integral is at most R times \(\int_0^u P_s h(x)\,ds\), so absorption proves both bounds.

Apply (1) and (3) to the Duhamel formula in §1 at an edge \(x\sim y\), taking \(t\ge4\) with \(AtR\le1/2\). We obtain
\[
 |h(y)-h(x)|\le C t^{-1/2}P_{At} h(x)
       +C_D\int_0^4 P_{s+1}|Lh|(x)\,ds
       +C\int_4^t s^{-1/2}P_{As}|Lh|(x)\,ds.
\]
The first term is at most \(2C t^{-1/2}h(x)\); the second costs \(O_D(Rh(x))\) by (5), since \(At\ge5\). For the third, \(\int_0^v P_{As}|Lh|(x)ds\le2Rv h(x)\) for \(v\le t\). Integration by parts against \(s^{-1/2}\), extending the lower limit to zero, bounds the term by \(4C R\sqrt t\,h(x)\).

If \(0<R\le1/(8A)\), choose \(t=1/(2AR)\). If \(R=0\), let t tend to infinity. We conclude
\[
              |h(y)-h(x)|\le C h(x)\sqrt R
                        \quad\text{when }R\le1/(8A).              \tag{6}
\]
On any edge whose larger h-value is at most \(2D\) times the smaller, (6) and the trivial bound when \(R>1/(8A)\) give
\[
               |\log h(y)-\log h(x)|\le C_D\sqrt{M_h a(x)} .
\]
The total of \(m(x)h(x)P(x,y)|\log h(y)-\log h(x)|^{2b}\) on these directed edges is at most \(C_b\int a^b\,d\mu\) by (4).

On any remaining edge orient it with \(h(y)=r h(x)\), \(r>2D\). Then \(a(x)\ge r/D-1\ge r/(2D)\). Both orientations together contribute
\[
             h(x)(1+r)(\log r)^{2b}
                    \le C_b h(x) r^b
                    \le C_{b,D} h(x) a(x)^b
\]
to the same sum, since \(b>1\) and \(m(x)P(x,y)=1\). A smaller endpoint is used at most \(m(x)\) times. Jensen on the incident increments now proves (B), completing the equivalence.

**What is left.** Equation (A) is a purely elliptic, signed or positive test. The proof above does not establish it from Ollivier contraction alone. In particular (1), though a helpful input to (B) after doubling is known, already implies the missing terminal variation estimate by summing the appropriate kernel differences and using reversibility; it would be circular to presume it in a proof of doubling.