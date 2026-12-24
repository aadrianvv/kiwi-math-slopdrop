# A continuum of restart fixed points for the frozen-percolation RDE on the binary tree

[Ráth–Swart–Terpai (2019 preprint, 2021 Annals), §1.7 immediately before Problem 7](https://arxiv.org/html/1910.09213#S1.SS7) predict a bivariate fixed point between their two previously known ones: two replicas should agree up to an intermediate freezing time and disagree afterwards. Problem 7 asks for **all** fixed points and all their domains of attraction. Here we verify the explicit intermediate prediction for every cutoff and identify the resulting pair as the conditionally independent replicas given all the early freezing data and all the activation marks. This gives a continuum of genuine non-scale-invariant fixed points with explicit laws and infinitely many strict information levels. It does not classify the full fixed-point set, arbitrary basins, or identify any finite-graph lightning limit. The earlier unconditioned nonendogeny theorem is used as input, not claimed anew.

### 1. Statement

Use the oriented binary tree. At each node the independent mark \(U\) is uniform on \([0,1]\). The recursive state is \(X=\Phi_U(\min(X_1,X_2))\), where \(\Phi_U(z)=z\) for \(z>U\), and \(\Phi_U(z)=\infty\) otherwise. Its distinguished law \(\nu\) is on \(I=[1/2,1]\cup\{\infty\}\), with \(\nu((t,\infty])=1/(2t)\) for \(1/2\le t\le1\). These are [RST (1.3)–(1.5), (1.16)](https://arxiv.org/html/1910.09213#S1.SS2). Let \(T^{(2)}\) be the bivariate recursion applied to two independent child pairs with their shared parent mark. Let \(\mu_*=\underline{\nu}^{(2)}\) be the known law of two root states conditionally independent given the full activation environment, with formula RST Remark 45, (3.86). For \(s\in[1/2,1]\), let \(Z_i^s=X_i\) if \(X_i\le s\), and \(Z_i^s=\infty\) otherwise, and define
\[
 \mathcal H_s=\sigma\big((U_i)_i,(Z_i^s)_i\big).
\]

For each coupling \(\mu\) of \(\nu\) with itself, define the affine restart \(R_s(\mu)\) as follows. Put \(q=1/(2s)\). With total probability \(1-q\), sample one value with law \(\nu\) conditional on \([1/2,s]\) and set both coordinates equal to it (this branch is omitted if \(s=1/2\)). With probability \(q\), sample \((A,B)\sim\mu\) and use \((D_s(A),D_s(B))\), where
\[
 D_s(x)=2s x\quad\text{if }2s x\le1,\qquad D_s(x)=\infty\quad\text{otherwise}.
\]
In particular \(D_s(\infty)=\infty\). Then \(R_s(\mu_*)\) is a fixed point of \(T^{(2)}\), and it is **exactly** the unconditional pair law of two root states sampled independently conditional on \(\mathcal H_s\). For \(s<t\le1\),
\[
 \mathbb E\big[\operatorname{Var}(\mathbf1_{\{X_\varnothing\le t\}}\mid\mathcal H_s)\big]
 =\big(f_{c_2}(1)-\tfrac12\big)\big(1/s-1/t\big)>0,                 \tag{1}
\]
where \(f_{c_2}\) is the explicit RST Theorem 12 function for the nontrivial MBBT law. Consequently \(\mathcal H_s\) is strictly contained in \(\mathcal H_t\) modulo null sets for every \(s<t\). For \(s\in(1/2,1)\) these are pairwise distinct nontrivial bivariate fixed points, each agreeing below \(s\) and disagreeing at every later threshold. The family joins the previously known two fixed points at \(s=1/2\) and \(s=1\).

### 2. Exact intertwining

We prove
\[
 T^{(2)}R_s=R_s T^{(2)}                                                   \tag{2}
\]
on all couplings of the given marginals. The same proof works with any finite number of replicas. In the high branch of \(R_s\) both outputs are \(>s\) almost surely (there is no atom at \(1/2\)), and for every finite \(t\ge s\) their one-coordinate *unconditional* upper tail is \(q\nu((t/(2s),\infty])=1/(2t)\). Thus \(R_s\) preserves the two marginals. In the two child pairs the lower/upper truncation at \(s\) is shared by the replicas. The parent lower/upper truncation is then also shared: the truncated recursion is obtained by mapping all child values \(>s\) to \(\infty\) before applying the recursion and truncating its answer. Hence the low part of the output is diagonal and has exactly its specified marginal law.

The probability that the parent is high in both replicas is \(q\), again by the marginal. If one child pair is low, any high result at the parent is \((\infty,\infty)\): the common minimum below \(s\) has failed the shared gate. If both pairs are high, the parent is always high, and this occurs with probability \(q^2\). On that branch, divide the finite output by \(2s\). The child states in original units have joint law \(\mu\) independently, truncated above \(L=(2s)^{-1}\). The rescaled uniform gate \(U/(2s)\) has density \(2s\) on \([0,L]\). Thus for any test of the output in original units that only looks for finite values in \([1/2,L]\), the probability, conditional on being high in both replicas, is computed with the original child pairs of law \(\mu\) and a gate of density \(q\cdot 2s=1\) on \([0,L]\). Indeed the all-high conditional branch has probability \(q^2/q=q\). In the original unscaled recursion a gate above \(L\) always yields both coordinates truncated to \(\infty\). Child truncation above \(L\) cannot change any event testing a finite coordinate at most \(L\), and the all-\(\infty\) atom follows by the complement. This identifies the high branch as \(D_s\) applied to \(T^{(2)}\mu\), proving (2). The arguments for \(s=1/2,1\) either apply unchanged up to zero-probability ties or follow directly.

More generally, on the oriented \(d\)-ary version with distinguished tail \((dt)^{-1/(d-1)}\), use \(q=(ds)^{-1/(d-1)}\) and scale by \(ds\). The all-high conditional probability is \(q^{d-1}=1/(ds)\), so (2) holds there as well, but this alone does not provide a nontrivial seed for \(d>2\).

### 3. Canonical conditional laws and the strict filtration

Let \(\mathcal H_{s,n}\) take the marks strictly above generation \(n\) (depth \(<n\)) and all truncated states through generation \(n\). The ancestor truncated states are deterministic functions of the terminal truncated states and the internal marks, by the truncation observation in §2. By the recursive-tree-process independence axiom, conditional on these observations the full states at depth \(n\) are independent; for a low truncation this state is known, and for a high truncation it has the conditional law \(\nu\mid X>s\). Drawing two full root variables independently from this finite-data conditional law is therefore equivalent to using one shared set of internal marks and independent child-pair inputs with law \(R_s(\nu\otimes\nu)\) at each leaf at depth \(n\). (The finite-data conditioning fixes the leaf truncations; the displayed input law is obtained on averaging over them.) The resulting unconditional pair law is
\[
 (T^{(2)})^n R_s(\nu\otimes\nu)
       =R_s\big((T^{(2)})^n(\nu\otimes\nu)\big).                           \tag{3}
\]
The conditional probability martingales for bounded continuous state tests converge to the conditional expectations given \(\mathcal H_s\). Testing products of two such functions identifies the limit of the left side in (3) as the pair law asserted in §1. The inner laws on the right converge to \(\mu_*\) by [RST (1.11)](https://arxiv.org/html/1910.09213#S1.SS3). Restart is continuous along these laws: its only possible discontinuity on the input side is at the threshold \(L\), with zero mass by the fixed one-coordinate marginal. Therefore the conditional pair law is precisely \(R_s(\mu_*)\). The same proof gives the exact \(k\)-replica conditional moment identity, with \(R_s\) acting on all \(k\) coordinates and the unconditioned canonical \(k\)-replica law as input.

For the seed, (3.86) and the marginal give
\[
 \mathbb P_{\mu_*}(A\le u<B)
 =\big(2-1/u\big)\big(f_{c_2}(1)-\tfrac12\big)
       \qquad(1/2\le u\le1).
\]
For \(R_s(\mu_*)\), the analogous gap at \(t>s\) is \(q\) times this expression at \(u=t/(2s)\), giving (1) by conditional independence. For \(t\le s\) the gap is zero by construction. Thus the onset of disagreement is exactly the cut \(s\). Equivalently under the RST binary-to-MBBT map \(y=2-1/x\), the intermediate pairs agree on a nonempty interval next to zero but differ above it; they are not scale invariant in the sense of RST (1.34). Distinct cuts give distinct laws regardless of that parametrization.

Finally the affine intertwinement applies also to the measure ODE \(\dot\mu=T^{(2)}(\mu)-\mu\) in the original Problem 7: it sends each solution trajectory in the given-marginal class to the restarted trajectory. This gives a family of fixed points and a dynamical transfer identity, not a classification of all attraction domains.