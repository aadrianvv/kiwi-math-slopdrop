# Reversible shorting can slow mixing by the full logarithmic factor

For a finite irreducible transition matrix \(P\), write \(H(P)=\sup_x\inf_T E_xT\), where the infimum is over randomized stopping times with \(X_T\) distributed as the stationary law. For a surjection \(f\), write \(\bar P\) for the **stationary-flow quotient**: \(\bar\pi_a=\sum_{f(x)=a}\pi_x\) and \(\bar\pi_a\bar P_{ab}=\sum_{f(x)=a,f(y)=b}\pi_xP_{xy}\). This need not be the law of \(f(X)\) away from stationary one-step transitions. Let \(q\ge2\) be the number of quotient states.

* There are lazy reversible chains with \(H(\bar P)/H(P)\asymp\log(1/\bar\pi_{\min})\), even when the lift has a weighted tree as its non-loop support and the quotient is birth–death. This is the full logarithmic order of the general reversible lifting upper bound.
* At every fixed \(q\), the exact supremum of \(H(\bar P)/H(P)\) over finite reversible lifts is \(q-1\). Laziness and the same tree/birth–death restrictions do not lower this supremum.

**Source and prior.** [Aldous–Fill, Chapter 4 (11 October 1994), Open Problem 4.45](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S6.html) asks whether \(H(\bar P)\le K H(P)\) universally, and in particular for \(K=1\). This was already answered **negatively** by [Fang Chen, László Lovász and Igor Pak, *Lifting Markov Chains to Speed up Mixing*, STOC 1999, §3.2 and Example 3.5](https://www.math.ucla.edu/~pak/papers/stoc2.pdf#page=5): their lower ratio is of order \(\log(1/\bar\pi_{\min})/\log\log(1/\bar\pi_{\min})\), against the \(128\log(1/\bar\pi_{\min})\) upper bound of their Corollary 3.4. [Ganapathy, *Robust Mixing*, EJP 2007](https://doi.org/10.1214/EJP.v12-398) gives a different route to the logarithmic upper bound. The new conclusions concern sharp loss, not the already known negative answer. The construction below replaces a single factorial-weight hairy spine by private, geometrically biased routes that never encounter a later branch's large waiting mass. Targeted searches for reversible lifting, shorting, and the sharpness gap did not locate the full lower order or the sharp quotient-cardinality supremum.

## 1. Two elementary stopping identities

For distinct states \(x,y\) write \(h_y(x)=E_xT_y\), with \(h_y(y)=0\), and \(\Pi(x,y)=\pi_y\). The fundamental matrix \(G=(I-P+\Pi)^{-1}-\Pi\) satisfies \(G(I-P)=I-\Pi\) and the analogous identity on the other side. The normalized kernel \(g(x,y)=G(x,y)/\pi_y\) is symmetric for reversible \(P\). The hitting Poisson equation gives
\[
 h_y(x)=g(y,y)-g(x,y),\qquad h_y(x)-E_\pi T_y=-g(x,y).
\]
In particular the optimum at \(x\) is \(H_x=\max_y[-g(x,y)]\). For completeness, if an integrable stationary stopping rule has expected pre-stop occupation vector \(m\), then \(m(I-P)=\delta_x-\pi\), so \(m(y)=\pi_y(E_xT+g(x,y))\ge0\). Conversely, with \(t=\max_y[-g(x,y)]\) and \(m(y)=\pi_y(t+g(x,y))\), stop at each arrival to \(y\) with probability \(\pi_y/(\pi_y+m(y))\), independently given the arrival. All these probabilities are strictly positive. Its expected arrival vector is \(\pi+m\), since that vector solves the occupation equation for the substochastic transition with continuation probability \(m(y)/(\pi_y+m(y))\); the solution is unique by geometric killing. Its terminal law is \(\pi\) and its mean number of transitions is \(\sum_y m(y)=t\). This is the usual optimal access identity, also [Aldous–Fill, Theorem 9.4](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch9.S1.html).

For any distinguished state \(z\), symmetry gives \(H_z=\max_y(h_z(y)-E_\pi T_z)=M_z-E_\pi T_z\), where \(M_z=\max_x E_xT_z\). One may first hit \(z\) and then use its optimal rule; using \(y=z\) for the lower bound yields
\[
 M_z-E_\pi T_z\ \le H(P)\le 2M_z-E_\pi T_z.                               \tag{1}
\]
On a weighted graph with unnormalized state masses \(w_x\) and symmetric edge conductances \(c_{xy}=w_xP_{xy}\), suppose removal of edge \(ab\) leaves a component \(A\) containing \(a\). Then
\[
                        E_aT_b=\frac{\sum_{x\in A}w_x}{c_{ab}}.           \tag{2}
\]
Indeed \(h_b\) solves \((I-P)h_b=1\) on \(A\); summing against \(w\) cancels internal contributions and leaves \(c_{ab}h_b(a)\). Holding probabilities cause no change.

## 2. Staggered private branches

Fix an integer \(k\ge1\), numbers \(B>r>1\), \(L\ge2\), and \(s\ge1\). Create \(k\) separate paths indexed \(i=0,\ldots,k-1\); path \(i\) has one vertex \(v_{i,j}\) in each level \(i\le j<k\). The paths meet only at \(z\) in level \(k\). Its edge across \(j,j+1\), including the terminal edge to \(z\), has conductance
\[
                        c_{i,j}=B^i r^{\,j-i}.
\]
Give its first vertex \(v_{i,i}\) mass \(LB^i\), and every later vertex \(v_{i,j}\) mass \(2(c_{i,j-1}+c_{i,j})\). Give \(z\) mass \(s\) times the total of all other masses. Set \(P_{xy}=c_{xy}/w_x\) on these edges, with the remaining probability holding. This chain is lazy and reversible (the sum of incident conductances at \(z\) is at most half the mass of all paths). Its stationary root probability is \(s/(1+s)\). Short all vertices in the same level. The quotient is a lazy weighted path with the same root probability.

In the lift, on path \(i\) the mean time from level \(j\) to \(j+1\) is the prefix mass divided by \(c_{i,j}\), by (2). The first vertex contributes \(Lr^{-(j-i)}\). Later vertices together contribute at most \(2(1+r^{-1})/(1-r^{-1})\) to each such passage mean. Summing successive passages toward \(z\) gives
\[
 M:=\max_x E_xT_z\ \le\ \frac{L}{1-r^{-1}}+\frac{2(1+r^{-1})k}{1-r^{-1}},
 \qquad H(P)\le 2M.                                                       \tag{3}
\]
In the quotient, the edge conductance across \(j,j+1\) is
\[
                    C_j=\sum_{i=0}^{j}B^i r^{j-i}
                        \le \frac{B^j}{1-r/B}.
\]
The fresh path's first vertex contributes \(LB^j\) to the mass of level \(j\), irrespective of the mass in its other vertices. Thus (2) in the quotient gives mean passage at least \(L(1-r/B)\) at each of its \(k\) edges. The worst mean time to \(z\) is from level \(0\), since every route to \(z\) goes through each intermediate level. By (1),
\[
                         H(\bar P)\ \ge\ \frac{s}{1+s}\,kL(1-r/B).       \tag{4}
\]

First take \(r=2,\ B=4,\ L=2k,\ s=8\) and let \(k\to\infty\). Equations (3)–(4) give \(H(P)=O(k)\) and \(H(\bar P)=\Omega(k^2)\). The mass of level \(j<k\) is between \(L4^j\) and \((L+C)4^j\), by the geometric sum above (with an absolute \(C\)); level zero has mass exactly \(L\). Thus \(\bar\pi_{\min}\asymp 4^{-k}\) and we have the full claimed logarithmic ratio, using the prior upper bound for the reverse inequality. The same order of loss occurs for ordinary lazy total-variation mixing: in the lift, hitting \(z\) then running for any remaining time has distance at most \(1-\pi_z\), and the chance not to hit it by time \(t\) is at most \(M/t\). In the quotient, the chance of a right move at any step is at most \(1/k\) since \(C_j\le 2\cdot4^j\) and the mass at level \(j\) is at least \(2k\cdot4^j\). Starting at zero, \(\Pr(T_z\le t)\le t/k^2\) by counting the necessary \(k\) right moves. This gives a \(ck^2\) lower mixing bound at any fixed small positive accuracy, including \(1/4\); the lift is \(O(k)\) at \(1/4\). The matching logarithmic upper order for these examples also follows directly by applying standard lazy spectral mixing to the quotient, or by the usual equivalence with \(H\) for lazy reversible chains.

## 3. Exact supremum at fixed quotient size

For any irreducible chain, choose a stationary target independently and stop at its first hit. Its mean is the Kemeny constant \(K(P)=\sum_{y}\pi_y h_y(x)=\operatorname{tr}G\), independent of \(x\) by the displayed hitting formula. For a reversible \(q\)-state chain, \(K(P)=\sum_{i=2}^{q}(1-\lambda_i)^{-1}\le(q-1)\tau_{\mathrm{rel}}(P)\), where the relaxation time uses the second largest eigenvalue, not its absolute value. Pulling back quotient functions through \(f\) preserves the Dirichlet form and variance, so \(\tau_{\mathrm{rel}}(\bar P)\le\tau_{\mathrm{rel}}(P)\). Finally, \(\tau_{\mathrm{rel}}(P)\le H(P)\): choose a mean-zero eigenfunction \(u\) at \(\lambda_2\), normalized by \(\|u\|_\infty=1\), and a start with \(u(x)=1\) after changing sign if necessary. A stationary stopping rule of finite mean gives \(1=(1-\lambda_2)E_x\sum_{j<T}u(X_j)\le(1-\lambda_2)E_x T\), by bounded stopped martingale increments and integrability of \(T\). Hence universally
\[
                         H(\bar P)\le (q-1)H(P).
\]

For sharpness we modify just the terminal level of the fan. Keep \(k=q-1\) fixed, \(r\to\infty\), \(B=r^2\), \(L\to\infty\). Let \(S\) be the total mass in the \(k\) private paths. They now meet at a vertex \(b\) of mass \(4S\). Add an edge from \(b\) to a new terminal vertex \(z\), with **both \(b,z\) in quotient level \(k\)**. Set \(s=\sqrt L\), \(w_z=5sS\), total mass \(W=5(1+s)S\), and \(c_{bz}=W/L\). Since the sum of incoming private-edge conductances at \(b\) is at most \(S/2\) and \(c_{bz}=o(S)\), the two terminal vertices remain lazy for large \(L\). The quotient retains all the private-level masses and conductances \(C_j\), and its root level has mass probability \(1-1/[5(1+s)]\). By (2) and the lower bound in (1), \(H(\bar P)\ge kL(1-o(1))\).

The invisible terminal edge prevents the factor two from two private branches in estimating the lift's stationary stop. To see the sign, orient each tree cut away from \(z\) and let \(A_e\) be the component on the side not containing \(z\). The centered cut indicators \(F_e=\mathbf1_{A_e}-\pi(A_e)\) are a basis of the centered functions (their increments distinguish all edges); their Dirichlet Gram matrix is diagonal with entries \(c_e/W\), since each indicator changes only across its own edge. Hence the Green kernel of §1 is
\[
                        g(x,y)=\sum_e \frac{F_e(x)F_e(y)}{c_e/W}.         \tag{5}
\]
Indeed the right side, as a function of \(y\), represents point evaluation at \(x\) on centered functions for the Dirichlet inner product, which uniquely characterizes the inverse kernel there.

Positive terms of \(-g(x,y)\) at private edges can arise only when the edge separates \(x,y\), and each is at most \(w(A_e)/c_e\). The sum of this bound along the private path from any vertex to \(b\) is at most \(M_{\rm priv}=L/(1-r^{-1})+2(1+r^{-1})k/(1-r^{-1})=L(1+o(1))\), by exactly the path-prefix computation in (3). For \(x,y\ne z\), the private contribution is at most \(2M_{\rm priv}\); the edge \(bz\) contributes the **negative** term \(-L(s/(1+s))^2\). This gives \(-g(x,y)\le L(1+o(1))\). If exactly one of \(x,y\) is \(z\), the private contribution is at most \(M_{\rm priv}\), and \(bz\) contributes \(Ls/(1+s)^2=o(L)\). If \(x=y=z\), then \(-g(z,z)\le0\). Thus \(H(P)=\max_{x,y}[-g(x,y)]\le L(1+o(1))\), while \(H(\bar P)\ge kL(1-o(1))\). This reaches the upper ratio \(q-1\) as a supremum. Attainment for \(q>2\) and graph classes requiring an unweighted regular lift are not asserted.
