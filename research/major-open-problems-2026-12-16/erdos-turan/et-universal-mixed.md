# Universal mixed-load obstruction and an infinite thin basis with factorial tails

Write \(r_{D,U}(v)=|\{(d,u)\in D\times U:d+u=v\}|\), \(r_U=r_{U,U}\), and \(\mathcal E(U)=\sum_v r_U(v)^2\). Put \(L(x)=\log x/\log\log x\) for large \(x\) and \(\Phi_\delta(t)=\exp(\delta t\log(2+t))\). Fix
\[
        0<\theta<1/8,\qquad 0<\eta<1/2-4\theta.
\]

**Finite theorem.** In any finite abelian group of order \(N\), and for any fixed \(C_0>0\), some \(D\) with \(|D|\le C_0\sqrt N\) simultaneously satisfies
\[
           \max_v r_{D,U}(v)\ge\lfloor\theta L(N)\rfloor              \tag{1}
\]
for every \(U\) of size at least \(c\sqrt N\) and energy at most \(N^{1+\eta}\), for all sufficiently large \(N\) (fixed \(c>0\)). In particular this applies to **all** complete bases \(U\) of uniformly bounded self load: the count identity gives \(\sqrt N\le|U|\ll\sqrt N\), and \(\mathcal E(U)=O(N)\). Thus the order of the mixed bound in [Astronage, Proposition 4.4](https://hexagonmath.org/pdf/2612.00888v1#page=6) against arbitrary old sets is necessary even without any restriction to triangular-table candidates, since there \(N=p^{32}\). In groups admitting a complete basis of uniformly bounded load we may alternatively make \(D\) itself complete, with \(|D|=O(\sqrt N)\) and \(\sum_v\Phi_\delta(r_D(v))=O(N)\) for some \(\delta>0\). This last version does not assert an arbitrarily small size constant.

**Infinite theorem.** There is an asymptotic basis \(D\subseteq\mathbb N\) of order two and constants \(C,\delta>0\) such that
\[
 \sum_{n\le x}\Phi_\delta(r_D(n))=O(x),\qquad
 |D\cap[1,x]|\asymp\sqrt x,\qquad r_D(n)=O(L(n)).                 \tag{2}
\]
For every fixed \(c>0\) and all sufficiently large \(N\), **every** \(S\subset[0,N)\cap\mathbb Z\) with \(|S|\ge c\sqrt N,\ \mathcal E(S)\le N^{1+\eta}\) satisfies
\[
              \max_{2N\le n<CN}r_{D,S}(n)\ge\lfloor\theta L(N)\rfloor .  \tag{3}
\]
This includes the prefixes of every order-two asymptotic basis with bounded square mean of its representation function. In particular use the prefixes of \(D\) itself, obtaining \(\limsup r_D(n)/L(n)\ge\theta\). The average in (2) bounds all fixed power means. The matching pointwise upper bound by itself is due to Astronage; the average-tail observation uses the random last three planes in that proof. Neither theorem is a lower bound for all individual bases. The old sets here cannot have a uniform pointwise self cap in the complete version, since \(U=D\) would then violate (1).

## 1. Small witnesses of every low-energy candidate

Fix \(B>3\) such that \(\eta+(B+1)\theta<1/2\), and put \(m=\lfloor\sqrt N/(\log N)^B\rfloor,\ k=\lfloor\theta L(N)\rfloor\). Take a random \(R\) by independent inclusion with probability \(\rho=b/\sqrt N\), where \(b>0\) is fixed. Use either the whole finite group and all its targets, or the integer block \([N,3N)\) and the \(N\) targets in \([2N,3N)\); in the latter case the candidates lie in \([0,N)\), so their reflections lie in the random block.

For a fixed \(m\)-set \(S\) of energy at most \(N^{1+\eta}\), take the events \(E\subset R\) for each index \((v,E)\) where \(v\) is a target and \(E\) a \(k\)-subset of \(v-S\). The sum of probabilities is
\[
 \mu=N\binom mk\rho^k\ge N(m\rho)^k/(2k!),
\]
since \(k^2=o(m)\). Let \(J(t)=|S\cap(S+t)|\). Then \(\sum J=m^2\) and \(\sum J^2=\mathcal E(S)\). For ordered pairs of indices whose required subsets intersect in exactly \(\ell\ge1\) places, the sum of joint probabilities is at most
\[
 \Delta_\ell\le
 N\rho^{2k-\ell}\sum_t\binom{J(t)}{\ell}\binom{m-\ell}{k-\ell}^{\!2}.
\]
Indeed there are at most \(N\) ordered target pairs per difference, and after the shared elements are chosen we may ignore the disjointness of the remaining choices in bounding their number. This estimate even allows identical required subsets. For \(\ell=1\), \(\Delta_1/\mu^2\le4k^2/(N\rho)\). For \(\ell\ge2\) use the improvement
\(\sum J^\ell\le m^{\ell-2} N^{1+\eta}\) to get
\[
 \sum_{\ell=2}^k\frac{\Delta_\ell}{\mu^2}
 \le \frac{4N^\eta}{m^2}
  \sum_{\ell=2}^k\frac{(k!)^2 (m\rho)^{-\ell}}{\ell!((k-\ell)!)^2}
 \le \frac{4N^\eta}{m^2}\,k!(1+(m\rho)^{-1})^k
 \le N^{-1+\eta+(B+1)\theta+o(1)}=o(N^{-1/2}).
\]
Here \(1/\mu\) also is \(o(N^{-1/2})\). By [Janson's inequality, e.g. Janson–Warnke (2)](https://arxiv.org/pdf/1406.1248#page=1), the no-event probability is at most \(\exp(-\Omega_b(\sqrt N/k^2))\). If distinct required subsets are desired, append one private independent Bernoulli variable of mean \(1/2\) to each event; this halves \(\mu\), reduces the distinct-index overlap terms by a factor four, and only increases the no-event probability.

This defeats the number \(\exp(O(m\log N))\) of possible \(S\), since \(B>3\). Thus with probability \(1-o(1)\) one random set works for all \(m\)-sets in the energy range. Every larger candidate in the range inherits the conclusion by taking any \(m\)-subset, since energy is monotone. Taking \(b<C_0/2\) in the group case gives the size requirement as well, proving (1).

## 2. Tail bookkeeping

We use the following elementary estimates. A sum of independent variables in \([0,K]\) with total mean bounded by a fixed constant has \(\mathbb E\Phi_\delta\) bounded by a constant for sufficiently small fixed \(\delta>0\). In fact convexity bounds its moment generating function at \(t\ge0\) by \(\exp((e^{Kt}-1)\mathbb E X/K)\), for \(X\) the sum. Taking \(t=(\log z)/K\) gives the tail \(\exp(-z\log z/K+O(z))\) at \(z\ge2\); summing over unit intervals proves the claim. A bounded sum of such terms, not necessarily independent, with bounded multiplicities also works after reducing \(\delta\): for \(r\le H\max_j x_j,\ H\ge1\),
\[
 \Phi_\delta(r)-1\le\sum_j(\Phi_{\delta_0}(x_j)-1)
 \quad\text{if}\quad \delta H(1+\log H/\log 2)\le\delta_0.          \tag{4}
\]

In the complete finite variant adjoin to \(R\) a fixed complete basis \(U_0\) of cap \(K\). The mixed count \(r_{R,U_0}(v)\) is a Bernoulli sum of bounded mean since \(|U_0|\le\sqrt{KN}\). For each \(v\) the off-diagonal unordered pairs summing to \(v\) are disjoint, hence their successes for \(R\) are independent with probability \(\rho^2\); they are disjoint from the diagonal tests as well. The diagonal has at most \(|\ker(2)|\le K\sqrt N\) candidates, because \(2U_0\) here meaning the **dilated** set has size at least \(|U_0|/K\ge\sqrt N/K\). The mean is bounded, so \(\mathbb E\Phi_\delta(r_{R\cup U_0}(v))=O(1)\). Markov's inequality for the sum and the high-probability conclusion of §1 give the variant.

## 3. A factorial-tail version of Astronage's integer stage

We record precisely the input needed for iteration. Put \(M=p^{32}\), \(p\) prime, and fix positive constants \(J,H\), with \(H\ge5\) an integer. Given \(P\subset [0,HM)\cap\mathbb Z\), \(|P|\le J\sqrt M\), there is a stage \(T\subset[M,HM)\cap\mathbb Z\), \(|T|\le J_0\sqrt M\), for all sufficiently large \(p\), such that
\[
 [3M,(2H-1)M)\cap\mathbb Z\subset T+T,\qquad
 \max_n r_T(n)\le K_0,\qquad
 \sum_n(\Phi_{\delta_0}(r_{P,T}(n))-1)=O_{J,H}(M).                 \tag{5}
\]
Here \(J_0,K_0\) depend only on \(H\); \(\delta_0>0\) may depend on \(J,H\).

To verify this, use the primary [Astronage proof, §§2–5](https://hexagonmath.org/pdf/2612.00888v1#page=4). Take the old set in \(V=(\mathbb F_p^2)^{16}\) obtained by reducing \(P\) modulo \(M\) and undoing the base-\(p\) bijection \(E\) of §5; its size is at most \(Jp^{16}\). Choose the linear coordinates of Lemma 3.2 and the first thirteen planes of Lemma 4.2. At each fixed target there are then at most \(C_{13}p^3\) old survivors. Use independent uniform shift triples per accepted depth-thirteen prefix as in Lemma 4.3. The final mixed count is a sum of independent variables (one per prefix), each at most six by the line assertion of Lemmas 3.2 and 2.2, and of total mean at most \(C_{13}p^3(3/p)^3\). Instead of a union bound, apply §2 and average over all \(M\) targets. One realization gives the moment sum \(O_J(M)\). The resulting \(U\subset V\), undoing the linear change of coordinates, has \(|U|\le 3^{16}p^{16}\), \(U+U=V\), and \(\max r_U\le18^{16}\) by Lemma 2.2.

For clarity, let \(\mathcal H\) denote the bounded carry set of §5 with \(|\mathcal H|\le2^{32}\) and put \(C=E(U)-\mathcal H\) in \(\mathbb Z/M\mathbb Z\). Use all representatives in \([M,HM)\) of the residues of \(C\), i.e. Lemma 5.2 with length parameter \(H-2\). This gives the coverage and size in (5), and the self bound by the bounded number of carries, corrections and representatives in Lemmas 5.1–5.2. More explicitly, writing \(D_0\subset V\) for the old set, for each \(n\)
\[
 r_{P,T}(n)\le H\sum_{\rho',u\in\mathcal H}
               r_{D_0,U}\big(E^{-1}(\bar n+\rho'-u)\big).
\]
Indeed \(\rho'\) is the new correction and \(u\) the overflow; the old first residue has at most \(H\) representatives in the permitted interval. Each displayed shift and inverse bijection permutes the modular targets, and all integer sums lie in \([0,2HM)\). Apply (4) and sum to obtain (5).

## 4. Infinite construction

Choose successive primes \(4^j<p_j<2\cdot4^j\), with \(M_j=p_j^{32}\), starting at a sufficiently large index. Thus \(2^{32}<M_{j+1}/M_j<8^{32}=:B_0\). Fix \(H=2B_0+2\) and the size constant \(J_0\) of (5). At stage \(j\), put \(M=M_j\), and let \(P\) be the union of earlier stages, which consist of sets of size at most \((4+J_0)\sqrt{M_i}\) in \([M_i,HM_i)\). Hence \(P\subset[0,HM)\) and \(|P|\le J_1\sqrt M\) for a fixed \(J_1\).

First choose \(R\subset[M,3M)\) by the integer experiment of §1 with \(N=M,\ b=1\). With probability tending to one, \(R\) satisfies the simultaneous conclusion there and \(|R|\le4\sqrt M\). Conditional on the fixed earlier \(P\), for each \(n\) the variables \(r_{P,R}(n)\) and \(r_R(n)\) separately have the bounded-mean independent-sum form of §2 (at most one diagonal in the integers). Thus one may simultaneously arrange
\[
 \sum_n\big[\Phi_{\delta_1}(r_{P,R}(n))-1+
                   \Phi_{\delta_1}(r_R(n))-1\big]=O_H(M)
\]
by expectation and Markov. Now use (5) with old set \(P\cup R\) and \(J=J_1+4\), giving \(T\). The new stage is \(R\cup T\). All size and threshold constants are uniform and independent of the earlier choices.

Take \(D\) to be the union. The coverage intervals in (5) overlap and run to infinity. The geometric size bounds and coverage give the asserted thinness. Assigning pairs by the latest stage used (choosing one stage per element if necessary), the total count is bounded above by the sum of the stage contributions
\[
                 2r_{P,R}(n)+r_R(n)+2r_{P\cup R,T}(n)+r_T(n).
\]
These vanish outside \(M_j\le n<2HM_j\), so only a bounded number occur at a given \(n\). By (4), the moment sums up to \(x\) are \(O(x)+O(\sum_{M_j\le x} M_j)=O(x)\). This yields the pointwise upper bound in (2), since \(\Phi_\delta(r_D(n))\ll n\).

Finally for a large \(N\) choose the least \(M_j\ge N\), so \(M_j\le B_0N\). Every \(S\) in (3) lies in \([0,M_j)\), has energy \(\le M_j^{1+\eta}\), and eventually has at least \(\lfloor\sqrt{M_j}/(\log M_j)^B\rfloor\) elements. This stage's \(R\) supplies a mixed load at least \(\lfloor\theta L(M_j)\rfloor\) on \([2M_j,3M_j)\). The inclusion \(R\subset D\) and eventual monotonicity of \(L\) prove (3) with \(C=3B_0\).

This strengthens the arbitrary-old-set lower bound by removing the candidate-family restriction via small witnesses and energy. It does not subsume the different obstruction in which the old set has a **uniform** self cap but the new set is restricted to triangular tables. The moment upgrade uses the last-step random variables of Astronage; no independent new construction of the underlying finite parabola basis is intended. Priority for these particular mixed and averaged refinements remains provisional.
