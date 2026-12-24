# Local regeneration gives capacity bounds for nonordered tree targets

*Research draft. Independently checked; no external peer review.*

Let \(T\) be an arbitrary locally finite rooted tree. Attach a Markov process to \(T\): from a depth-\(n\) vertex in state \(x\), each child independently takes a live state according to the subprobability kernel \(K_n(x,dy)\), and is killed with the missing probability. Killed vertices have no live descendants. The state spaces may be arbitrary standard Borel spaces and may depend on the level. The root is live with a specified state distribution. On a single deterministic ray, write \(p_n>0\) for survival through depth \(n\), with \(p_0=1\); write \(\nu_n\) for the conditional state distribution at that depth and \(\beta_n=p_{n+1}/p_n\), so \(\nu_n K_n=\beta_n\nu_{n+1}\). Put
\[
 \operatorname{Cap}_p(D)
 =\left[\inf_\sigma \iint \frac{d\sigma(\xi)d\sigma(\zeta)}
                                    {p_{|\xi\wedge\zeta|}}\right]^{-1}
\]
for a set \(D\) of rays, the infimum over probability measures on it. The diagonal convention uses \(p_\infty=\lim_n p_n\).

**Theorem.** Suppose some \(\alpha,\eta>0\) and measurable sets \(A_n\) satisfy, uniformly in \(n\),
\[
 \nu_n(A_n)\ge\alpha,\qquad
                  K_n(x,\cdot)\ge\eta\,\beta_n\nu_{n+1}(\cdot)
                     \quad\text{for }\nu_n\text{-a.e. }x\in A_n.     \tag{1}
\]
There is a universal-in-the-tree bound \(P(\text{a live ray in }D)\le C_{\alpha,\eta}\operatorname{Cap}_p(D)\) for every compact \(D\subset\partial T\). Every distribution of a measurably selected live ray, on the event that there is one, has finite energy for \(1/p_{|\xi\wedge\zeta|}\). If additionally for all \(k\le n\)
\[
 \int \left[K_k K_{k+1}\cdots K_{n-1}1(x)\right]^2\,d\nu_k(x)
                           \le C_2(p_n/p_k)^2,                       \tag{2}
\]
then the reverse bound \(P(\text{a live ray in }D)\ge C_2^{-1}\operatorname{Cap}_p(D)\) holds as well.

This gives both [Pemantle 1995, §5, Conjectures 1 and 2](https://arxiv.org/pdf/math/0404100#page=25) for targets represented by these killed state processes when the live finite prefixes are the extendable prefixes used to define \(p_n\) (or when they have the same probabilities). The theorem itself uses the actual finite survival probabilities of its process. We do not assert either conjecture for an arbitrary target. The lower bound (2) is the standard quasi-Bernoulli second moment, [Lyons 1992, Theorem 2.4, eq. (2.4), printed pp. 2052–2053](https://rdlyons.pages.iu.edu/pdf/rwcpt-pub.pdf#page=10). The upper bound here uses local regeneration rather than uniform conditional continuation as in Lyons's eq. (2.5), or the total-positivity comparison in [Pemantle–Peres, Theorem 4.6](https://arxiv.org/pdf/math/0404042#page=33). Section 3 gives an infinite-state genuinely nonordered example in which (2.5) fails even for same-depth terminal vertices. Finite irreducible killed chains are not claimed as new: their uniform Perron survival bounds already permit Lyons's comparison directly.

## 1. Capacity recursion and the crucial pair loss

Truncate the tree at depth \(N\). At a vertex of depth \(n\), let \(F_v(x)\) be the probability of reaching depth \(N\) alive from state \(x\) there, and \(a_v=\int F_v\,d\nu_n\). For each child \(i\) of \(v\), put \(q_i(x)=K_nF_i(x)\) and \(b_i=\int q_i\,d\nu_n=\beta_n a_i\). Conditional on \(x\), the child success events are independent, so
\[
 a_v=\int\left[1-\prod_i(1-q_i(x))\right]\,d\nu_n(x).
\]
For any finite list \(q_i\in[0,1]\),
\[
 \sum_iq_i-\left[1-\prod_i(1-q_i)\right]
       =\sum_iq_i\left[1-\prod_{j<i}(1-q_j)\right]
       \ge\frac{\sum_{i<j}q_iq_j}{1+\sum_iq_i}.                       \tag{3}
\]
The inequality follows from \(1-\prod_{j<i}(1-q_j)\ge1-\exp(-\sum_{j<i}q_j)\) and \(1-e^{-u}\ge u/(1+u)\). When \(B=\sum_i b_i\le2\), the part of \(A_n\) where \(\sum_i q_i(x)\le 4/\alpha\) has \(\nu_n\)-measure at least \(\alpha/2\), by Markov's inequality. On that set (1) gives \(q_i(x)\ge\eta b_i\) for all children. Averaging (3) therefore yields
\[
            a_v\le B-\gamma\sum_{i<j}b_i b_j,\qquad
            \gamma=\frac{\alpha\eta^2}{2(1+4/\alpha)}>0.              \tag{4}
\]
In particular no bound on a child success function outside the small set was assumed.

Let \(c_v\) be the finite boundary capacity of the depth-\(N\) descendants of \(v\), with the kernel normalized to one at \(v\) and next retention \(\beta_n\). For a vertex at depth \(N\), \(c_v=1\); for an empty terminal boundary it is zero. Split a unit boundary flow among the children in proportions \(t_i\). The minimum energy for these proportions is \(1+\sum_i t_i^2[(\beta_n c_i)^{-1}-1]\), because the energy of two rays in distinct children is one. Minimizing this quadratic gives the exact recursion
\[
                  c_v=\frac{S}{1+S},\qquad
                  S=\sum_i\frac{\beta_n c_i}{1-\beta_n c_i}.          \tag{5}
\]
If one summand has \(\beta_n c_i=1\), the capacity is one; children of capacity zero contribute zero.

Choose \(C\ge2\) with \(2/(C-1)\le\gamma\). We prove \(a_v\le Cc_v\) by backward induction. The terminal cases are immediate and so is \(Cc_v\ge1\). Otherwise \(S<1/(C-1)\), and the inductive bounds give \(b_i\le C\beta_n c_i\), hence \(B\le CS\le2\). Put \(y_i=b_i/(C-b_i)\) and \(Y=\sum_i y_i\). Then \(Y\le S\). Since \(0\le b_i\le1\),
\[
 B-\frac{CY}{1+Y}
   =\frac{1}{1+Y}\sum_i\frac{b_i(B-b_i)}{C-b_i}
   \le \frac{2}{C-1}\sum_{i<j}b_i b_j .
\]
Equations (4)–(5) give \(a_v\le CY/(1+Y)\le Cc_v\). This proves the claimed finite-height bound. At the root, \(c_\rho\) is at most the finite-height survival probability for independent Bernoulli percolation with edge probabilities \(\beta_n\) by [Lyons's Theorems 2.1 and 2.3](https://rdlyons.pages.iu.edu/pdf/rwcpt-pub.pdf#page=5). Letting \(N\to\infty\), local finiteness gives the corresponding infinite events, and the independent probability is at most \(2\operatorname{Cap}_p\). Apply this also to the prefix tree of any compact \(D\), whose boundary is \(D\). This yields the stated upper bound.

For the lower bound, two successful paths to depth \(n\) sharing \(k\) edges have joint probability \(p_k\int(K_k\cdots K_{n-1}1)^2d\nu_k\), by independent continuations (the identity applies on the diagonal too). By (2) this is at most \(C_2p_n^2/p_k\). Weight successful leaves by the cylinder masses of a probability on \(D\), and divide by \(p_n\). The resulting count has mean one and second moment at most \(C_2\) times the energy of the probability. Cauchy–Schwarz and the decreasing finite-height events give the lower capacity bound.

## 2. Every witness law has finite energy

Let \(\sigma\) be the subprobability law of a measurable selected ray on the survival event. For any compact \(D\) we have \(\sigma(D)\le P(\text{a live ray in }D)\le C'\operatorname{Cap}_p(D)\). Put \(r_0=1\) on a stem edge added before the root, and \(r_j=p_j^{-1}-p_{j-1}^{-1}\ge0\) on edges into level \(j\ge1\). For a cutoff \(N\) let
\[
 U_N(v)=\sum_{w\preceq v} r_{|w|}\sigma([w]),\qquad
 I_N=\sum_{|v|\le N} r_{|v|}\sigma([v])^2 .
\]
The stem starts at potential zero. Then \(I_N\) is the Dirichlet energy of \(U_N\) and equals \(\int U_N\,d\sigma\), using its terminal cylinder values. Edges with zero resistance can be contracted; the potential and its clippings are constant on them.

For \(j\in\mathbb Z\), let \(D_j\) be the union of terminal cylinders where \(U_N\ge2^j\). The infinite capacity of \(D_j\) is at most the conductance to its selected depth-\(N\) vertices in this truncated network. Test that conductance with \(\min((U_N-2^{j-1})_+,2^{j-1})/2^{j-1}\). If \(E_j\) is the energy of the numerator, the disjoint dyadic intervals give \(\sum_j E_j\le I_N\) (on each edge the clippings split its potential increase into nonnegative pieces). Thus
\[
 \int U_N^2\,d\sigma\le\sum_j 2^{2(j+1)}\sigma(D_j)
      \le16 C'\sum_j E_j\le16 C'I_N.
\]
By Cauchy–Schwarz, \(I_N^2\le16C'\sigma(\partial T)I_N\); sending \(N\to\infty\) gives finite full energy. If one uses the conditional witness law rather than the subprobability, this only rescales its energy by a finite factor on positive survival.

## 3. A nonordered infinite-state test outside Lyons's uniform-continuation hypothesis

Take states \(0,r_1,r_2,r_3,1,2,\ldots\), with \(\ell(0)=1/2\), each \(\ell(r_i)=1/12\), and \(\ell(n)=2^{-n-2}\) for \(n\ge1\). Put \(\lambda=1/4\), \(u=\lambda/4\), and let
\[
 K(r_i,dy)=u\,\delta_{r_{i+1}}(dy)+u\,\ell(dy)\quad(i\bmod 3),
 \qquad K(n,\{n+1\})=u,\qquad K(n,\{0\})=\lambda 2^{-n-4}.
\]
All other entries in a numbered positive row are zero. Define
\[
               K(0,\{y\})=
                   \frac{\lambda\ell(y)-\sum_{x\ne0}\ell(x)K(x,\{y\})}
                        {\ell(0)} .
\]
In each column the subtracted mass is at most \(9\lambda\ell(y)/16\): at an \(r_i\) it is \(5\lambda\ell(y)/16\), at a numbered \(y\ge2\) it is \(9\lambda\ell(y)/16\), at \(y=1\) it is \(\lambda\ell(y)/16\), and at zero it is at most \(\lambda\ell(0)/16+\lambda/128\). Hence \(K(0,\cdot)\) is between \((7\lambda/8)\ell\) and \(2\lambda\ell\). All row sums are at most one, the chain is irreducible before killing, and \(\ell K=\lambda\ell\) by construction. Starting with \(\ell\), one has \(\nu_n=\ell\) and \(p_n=\lambda^n\); (1) holds using \(A_n=\{0\}\). There is no total ordering for which this kernel maps increasing test functions to increasing ones (or maps them to decreasing ones): on the three \(r_i\) the common term cancels, leaving a nontrivial cyclic permutation of the three distinct point masses, which can preserve or reverse no total order. All subsets of this countable state space are measurable, so increasing step tests separate any ordered pair.

Write \(q_t=K^t1\). The zero row gives \(q_t(0)\le2\lambda^t\), and the \(r_i\) rows give \(q_t(r_i)=u^t+u\sum_{j<t}u^j\lambda^{t-1-j}=O(\lambda^t)\). For numbered \(n\ge1\),
\[
      q_t(n)=u^t+\sum_{j<t}u^j\lambda\,2^{-(n+j)-4}q_{t-j-1}(0),
\]
so the same upper bound holds uniformly, proving (2). For each fixed \(t\ge1\), all finite states have \(q_t(x)>u^t\) (the zero row gives \(q_t(0)\ge(7/8)\lambda^t\)), but \(q_t(n)\to u^t\) as numbered \(n\to\infty\).

Now take a common ancestor \(v\) with \(M+2\) separate unary arms of length \(t\), with terminal vertices \(\sigma,\tau\) on two distinguished arms and \(A\) the \(M\) other terminals. They are at the same depth and removal of \(v=\sigma\wedge\tau\) disconnects \(\tau\) from every element of \(A\), as required in Lyons's displayed eq. (2.5). Given live connection to \(v\), its state has law \(\ell\). Conditional on successful connection to \(\sigma\) and on **no** connection to \(A\), the posterior at \(v\) is proportional to \(\ell(x)q_t(x)(1-q_t(x))^M\). For fixed \(t\), this law leaves every finite state set as \(M\to\infty\), since all those states have strictly higher \(q_t(x)\) than some sufficiently large numbered state. Therefore the conditional probability of connection to \(\tau\) tends to \(u^t\), whereas its probability conditional only on connection to \(v\) is \(\lambda^t\). Their limiting ratio \((u/\lambda)^t=4^{-t}\) tends to zero. One may realize all pairs \((M,t)\) on a single locally finite tree by attaching the corresponding finite arm sets at successive vertices of an infinite spine (with the spine not used as one of the tested arms). Thus no positive constant in the cited eq. (2.5) exists even on this one tree, while both bounds of the new theorem apply.
