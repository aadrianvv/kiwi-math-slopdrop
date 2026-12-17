# Counterexample to the sharp hypercube giant-component conjecture

Research checkpoint, 17 December 2026. This refutes **Conjecture 1.18** of Falgas-Ravry–Pfenninger (arXiv first posted 2021; RSA 2023), not their Conjectures 1.13–1.14 or Balister–Bollobás's 2012 high-dimensional critical-probability question. The random construction is theirs: the new observation is that their two-fibre example already contradicts their proposed sharp largest-component coefficient on cubes.

**Theorem.** Set \(p_*=4-2\sqrt3\), \(\theta_*=(3-\sqrt3)/2=\frac12(1+\sqrt{2p_*-1})\). For each \(n\ge2\), there is a vertex-state 1-independent bond percolation model on \(Q_n\) in which every edge has marginal **exactly** \(p_*\), and its largest open component satisfies
\[
\frac{|C_{\max}|}{2^n}\le \frac{3\sqrt3}{2}-2+o_{\mathbb P}(1)
=0.598076\ldots+o_{\mathbb P}(1)<\theta_*.
\]
For each fixed \(\varepsilon>0\), the bound with the \(o_{\mathbb P}(1)\) replaced by \(\varepsilon\) fails with probability at most \(2\exp(-2\varepsilon^2 2^{n-1})\).

## 1. Model and margins

Use \(Q_n=K_2\square Q_{n-1}\), writing \(L_x,R_x\) above each \(x\in Q_{n-1}\). Let \(a=\sqrt{p_*}=\sqrt3-1\). Independently at every vertex, assign \(L_x\) red with probability \(\theta_*\) and blue otherwise; assign \(R_x\) blue with probability \(a\) and a star otherwise. Open left-fibre edges exactly for like colors; open right-fibre edges exactly for two blue endpoints; open the matching edge \(L_xR_x\) except when \(L_x\) is red and \(R_x\) blue.

Any event on a set of edges is measurable in its endpoints' states, so vertex-disjoint edge sets give independent events, the full 1-independence condition. The three marginal probabilities are \(\theta_*^2+(1-\theta_*)^2=p_*\), \(a^2=p_*\), and \(1-\theta_*a=p_*\), respectively.

## 2. Component upper bound

Partition vertices into red left vertices together with their matched right stars (set \(A\)), and all other vertices (set \(B\)). Every open edge stays on one side: left preserves colors; any right-fibre open edge joins two blue vertices, both in \(B\); and a right star has only its matching edge, with the two endpoints on the same side by definition. A right blue matches only a left blue. Thus **without any claim of connectivity within either side** the largest component has at most \(\max(|A|,|B|)\) vertices.

The size \(|A|\) is the sum of \(N=2^{n-1}\) independent random variables \(1_{\{L_x\text{ red}\}}(1+1_{\{R_x\text{ star}\}})\in[0,2]\). Its mean is \(\theta_*(2-a)N\). Hence
\[
|A|/2^n\ \to\ \theta_*(2-a)/2
=(3-\sqrt3)^2/4=3-3\sqrt3/2<1/2
\]
in probability; Hoeffding applied after dividing each summand by 2 gives the probability asserted. The other side has limiting mass \(3\sqrt3/2-2\). The difference to the conjectured \(\theta_*\) is \((7-4\sqrt3)/2>0\), since \(49>48\); take \(\varepsilon\) smaller than this fixed gap.

## 3. Attribution and limits

- The original statement, for every fixed \(p>1/2\) and every 1-independent model of marginal at least \(p\) on \(Q_n\), is [Falgas-Ravry–Pfenninger, Conjecture 1.18](https://arxiv.org/pdf/2106.08674#page=6), also in the [published version](https://onlinelibrary.wiley.com/doi/full/10.1002/rsa.21129).
- Their [§2.1, Theorem 2.1(ii)](https://arxiv.org/pdf/2106.08674#page=9) introduces exactly the above two-fibre vertex rule on \(K_2\square G\). Their aim there is failure to join strict majorities in both fibres; the lower construction uses no assumption on \(G\)'s edges. Credit it unchanged. They do not calculate its total largest-component upper bound on \(Q_n\) there. That same construction, plus the partition mass computation above, gives the contradiction.
- A targeted primary-source search for an existing explicit refutation of Conjecture 1.18 (its number, title/authors, the two-state extremal prediction, and later hypercube threshold papers) did not find one; this is not certified priority. [Balister–Johnston–Savery–Scott, arXiv:2206.12335v2 Theorems 1.4, 1.9](https://arxiv.org/html/2206.12335v2) concerns giant *existence* at larger \(p\), not their sharp coefficient claim.
- This model only upper-bounds a fixed positive fraction, so it says nothing against giant existence at \(p_*\) or against the exact giant threshold being \(1/2\). It does not resolve the \(p_{1,c}(\mathbb{Z}^2\square Q_n)\) or \(\mathbb{Z}^d\) threshold limits.
