# The sandpile law in the connectivity window

[Jung, Lee and Yu](https://arxiv.org/abs/2603.12879) establish the group law above the connectivity threshold on the complete host. [Shen](https://arxiv.org/abs/2609.01413) treats nonsymmetric finite-field matrices when $n\alpha-\log n\to\infty$. Here the window allows isolated vertices with nonvanishing probability, and we track their count jointly with the finite part.

**Research draft, 12 December 2026.** The proposed law separates the effect of isolated vertices from the limiting finite group. The host can have deterministic missing edges. No computer calculation is needed.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r002.md)

## 1. Statement

Let $G_n$ be any simple graph on $n$ vertices with minimum degree at least $(1/2+\epsilon)n$ for fixed $\epsilon>0$. Retain each host edge independently with probability $q=q_n\le1/2$. Write $d_v$ for the host degrees and assume only
$$
 \lambda_n=\sum_v(1-q)^{d_v}=O(1).
$$
Let $I$ be the set of isolated vertices after sampling and let $L$ be the sampled graph Laplacian. Write
$$
 X=\ker(\mathbb Z^n\xrightarrow{\sum}\mathbb Z)/\operatorname{im} L .
$$
On connectivity this is the usual sandpile group. For a finite set of primes $\mathcal P$, let $Y$ be the tuple of Sylow subgroups of the torsion of $X$ at these primes.

**Theorem.** With probability tending to one the nonisolated vertices form a nonempty connected component. In total variation, the law of $(I,Y)$ is asymptotic to the following independent experiment.

1. Select each vertex independently with probability $(1-q)^{d_v}$.
2. Independently sample a finite group at each $p\in\mathcal P$ from Wood's symmetric law
$$
 \Pr(G)=
 \frac{\#\{\text{perfect symmetric bilinear pairings }G\times G\to\mathbb Q/\mathbb Z\}}
 {|G|\,|\operatorname{Aut}G|}\prod_{j\ge1}(1-p^{1-2j}).
$$

In particular the probability of connectivity is $e^{-\lambda_n}+o(1)$ and the same limiting finite group law holds conditional on connectivity. The free rank is $|I|$ with high probability. For the complete host at $q=(\log n+c)/n$, $c$ fixed, this gives an independent Poisson free rank of mean $e^{-c}$ in the limit, including at the threshold itself.

**Prior work.** [Wood](https://arxiv.org/abs/1402.5149) proves the symmetric law for constant edge probability on complete hosts. [Jung, Lee and Yu (JLY), Theorems 1.7 and 1.10](https://arxiv.org/abs/2603.12879) cover complete hosts for $q,1-q\ge c\log n/n$ with fixed $c>1$. Their Remark 1.8 explains the connectivity obstruction. Our approach uses their Fourier labels, isotropic subgroups and entropy method. Here we retain the contribution of rare exceptional labels through the additive window. A separate counting argument handles deterministic missing edges. The degree condition excludes balanced bipartite hosts, which have a [different law at two](p8d-bipartite-groups.md). See also the [multipartite argument](p8e-multipartite-groups.md) for nonsparse, nonidentical weights.

## 2. Homomorphism moments

For each fixed finite abelian group $H$ put $h=|H|$ and $M_H=\sum_{K\le H}|\bigwedge^2 K|$, summing over actual subgroups. We prove
$$
 \mathbb E\,|\operatorname{Hom}(X,H)|
   =M_H\exp((h-1)\lambda_n)+o(1). \tag{1}
$$
Assume $h>1$. First suppose $q\le 4\log n/n$. Since $n(1-q)^n\le\lambda_n$, we have $nq\ge\log n-O(1)$.

Use $T=H\times\widehat H$ with $\widehat H=\operatorname{Hom}(H,\mathbb Q/\mathbb Z)$ and $Q(g,\phi)=\phi(g)$. Its polar pairing $B(x,y)=Q(x+y)-Q(x)-Q(y)$ is perfect. Write $e(t)=\exp(2\pi i t)$. Fourier inversion gives
$$
 \mathbb E\,|\operatorname{Hom}(X,H)|=
 h^{-n-1}\sum_{x\in T^n}
 \prod_{vw\in E(G_n)}(1-q+q e(Q(x_v-x_w))). \tag{2}
$$
Indeed, a homomorphism on the sum-zero lattice has $h$ extensions with labels $g_v\in H$ on the basis. It descends to $X$ when the labeled map kills all Laplacian columns. Testing these $n$ conditions by the characters $\phi_v$ gives (2). There is no spanning requirement.

A conflict is an edge with $Q(x_v-x_w)\ne0$. Its factor has modulus at most $\exp(-c_H q)$ by squaring the modulus and using the finite set of phases. Call a coset $C=z+U$ maximal here if $|U|=h$ and $Q(U)=0$. Then $U=U^\perp$ by polarization and perfection. Each of the $h$ cosets of such a subgroup has size $h$.

There are exactly $M_H$ such subgroups. Project $U$ onto $K\le H$. Its kernel consists of the characters annihilating $K$, by orthogonality and cardinality. Thus a pair $(g,\phi)$ in $U$ specifies a character $\phi|_K$ depending only on $g$, and this homomorphism from $K$ to $\widehat K$ defines an alternating biadditive form by $Q(U)=0$. Conversely all such forms give the required subgroups by taking all character lifts (characters extend by finite abelian duality). Their count on $K$ is $|\bigwedge^2 K|$.

## 3. Concentration near a single coset

For any sufficiently small fixed $\gamma>0$ the sum of absolute contributions in (2) from assignments having more than $\gamma n$ entries outside **every** maximal coset is exponentially small. We spell out the counting since the host need not contain complete bipartite blocks.

Assignments with more than $A n/q$ conflicts cost at most $h^{n-1}e^{-c_H A n}$ altogether. Take $A$ sufficiently large. On the other assignments first remove vertices incident to more than $n/\sqrt{\log n}$ conflicts. There are $O(n/\sqrt{\log n})$ such vertices.

At each remaining vertex start with the whole set $T$ of possible labels. Consider the auxiliary graph on remaining vertex-label pairs. Two pairs are adjacent when the vertices form a host edge and those labels conflict. Choose a small constant $\eta>0$. While some **assigned** pair has degree at least $\eta n$ into the current possibilities, record it, remove its vertex, and delete all possibilities adjacent to it. When this would delete an assigned label, record its vertex and label as an exception and remove that entire vertex instead. At most $n/\sqrt{\log n}$ such exceptions occur per step. Each step deletes at least $\eta n$ possibilities, so there are at most $|T|/\eta$ steps. At the end delete all remaining pairs of degree at least $\eta n$ simultaneously. This retains all actual assignments on the remaining vertices.

There are $\exp(o(n))$ records, including the original high-conflict vertices, their labels, the successive choices and all exceptions grouped by step. This follows from the binomial bound for choosing $O(n/\sqrt{\log n})$ vertices with bounded labels. The record determines the remaining nonempty sets $A_v$ of possible labels, without having to reconstruct why the recorded choices were made. There are $m=n-o(n)$ remaining vertices. Delete any remaining host edge with even one conflicting pair in its two sets. The degree loss is at most $|T|\eta n$ per vertex. Choose $\eta$ so the resulting graph has minimum degree at least $(1/2+\epsilon/2)m$.

For each surviving edge $vw$, double differencing $Q(x-y)=0$ on $A_v\times A_w$ shows that the subgroups generated by the respective differences are orthogonal. Thus $|A_v||A_w|\le h^2$. If the maximum of $\log(|A_v|/h)$ is $b>0$, all neighbors of a maximizer have log ratio at most $-b$. The sum of log ratios is at most $-\epsilon m b$, with $b$ bounded away from zero by discreteness. If all sizes are at most $h$ and at least $\gamma n/2$ are smaller, there is again an exponential loss in the product of the sizes relative to $h^n$. Both losses absorb all records.

Otherwise remove the fewer than $\gamma n/2$ smaller sets. For $\gamma$ small the remaining graph still has minimum degree above half its order, so it is connected and every edge is in a triangle. At adjacent vertices the size-$h$ sets are full cosets of mutually orthogonal complementary subgroups, by equality in the cardinality argument. On a triangle all three subgroups therefore agree and are self-orthogonal. The cosets agree too. For $x,y,z$ from its three sets and $u$ in the common subgroup, subtract the identities
$$
 0=Q(x+u-y)-Q(x-y)=Q(u)+B(u,x-y)
$$
for $y$ and $z$. This gives $y-z\in U^\perp=U$. Compatibility now forces $Q(U)=0$. Connectedness propagates this one coset everywhere, proving the assertion.

We can sum separately over assignments within $\gamma n$ exceptions of each maximal coset. Overlaps cost exponentially little. Two distinct cosets intersect in at most $h/2$ points, so at least $(1-2\gamma)n$ labels would be confined to that intersection. The binomial choice of the exceptions and $h^2$ choices there preserve exponential decay after normalization for $\gamma$ small.

## 4. Counting exceptions in the critical window

Fix $C=z+U$ as above. Write $S$ for the vertices outside $C$, $s=|S|\le\gamma n$, and fix their labels. Sum over the other labels by using independent uniform labels on $C$ and multiplying by $h^{n-s}$. For any $x\notin C$ and $Y$ uniform on $C$,
$$
 \mathbb E e(Q(x-Y))=0,
$$
because the varying part is the nontrivial character $-B(x-z,\cdot)$ on $U$.

**Small sets.** For $s\le n/(\log n)^4$, at a vertex outside $S$ with $j$ neighbors in $S$, the expected product of its $j$ factors is
$$
 1-qj+O(q^2j^2)=\exp(-qj+O(q^2j^2)).
$$
The linear term uses the character cancellation, and the bound on higher terms follows by the binomial expansion since $qj=o(1)$. The exponent error may be complex. These products are independent across vertices outside $S$. Internal edges of $S$ give $\exp(O(qs^2))$. Using $\sum j=\sum_{v\in S}d_v-2e_{G_n}(S)$, the entire expectation equals
$$
 \prod_{v\in S}(1-q)^{d_v}\ \exp\big(O(qs^2+nq^2s^2)\big).
$$
The error in the exponent is $o(s)$ uniformly and $o(1)$ for fixed $s$. After normalization, the number of choices of labels contributes $h^{-1}(h-1)^s$. Set $\pi_v=(1-q)^{d_v}$. The sum of $\prod_{v\in S}\pi_v$ over size $s$ is at most $\lambda_n^s/s!$, and for fixed $s$ is $\lambda_n^s/s!+o(1)$ since $\max_v\pi_v=o(1)$. Summing by the exponential series gives $h^{-1}\exp((h-1)\lambda_n)+o(1)$ per coset.

**Larger sets.** For $n/(\log n)^4<s\le\gamma n$, every fixed vertex in $S$ has at least $n/3$ neighbors outside $S$. The sum over these neighbors of $1-\operatorname{Re} e(Q(x_v-Y))$ has mean at least $n/3$, independent terms in $[0,2]$, and is below $n/6$ with probability at most $e^{-c n}$ by Hoeffding. Except on a set of probability at most $n e^{-cn}$ the bound holds simultaneously for all vertices of $S$. The product modulus is then at most $e^{-qns/12}$ since each modulus is at most $\exp[-q(1-q)(1-\operatorname{Re} e(Q))]$. Thus the total per coset is bounded by
$$
 h^{-1}\sum_s\binom ns(h-1)^s\big(n e^{-cn}+e^{-qns/12}\big)=o(1).
$$
Take $\gamma$ small enough for the first term. For the second, $\log(en/s)=O(\log\log n)$ whereas $qn\ge\log n-O(1)$. Summing over the $hM_H$ cosets proves (1).

If $4\log n/n<q\le1/2$, all moduli are bounded by those at $q_0=4\log n/n$. The same bounds apply with $q_0$ to the absolute contributions off the exact cosets. For small nonempty $S$, use $|1-q_0+q_0 e(t)|=1-q_0(1-\operatorname{Re}e(t))+O(q_0^2)$ in the expansion, giving the same estimate with real errors. Since $\sum_v(1-q_0)^{d_v}=o(1)$ these contributions vanish. This proves (1) throughout.

## 5. Removing isolated vertices

Let $J=|I|$. Along any subsequence with $\lambda_n\to\lambda$, for every fixed $r\ge0$,
$$
 \mathbb E\left[\binom Jr|\operatorname{Hom}(X,H)|\right]
 \longrightarrow M_H e^{(h-1)\lambda}\frac{(h\lambda)^r}{r!}. \tag{3}
$$
Indeed any given $r$-set $S$ is isolated with probability $(1-q)^{-e_{G_n}(S)}\prod_{v\in S}\pi_v$. The remaining graph is sampled independently on the deleted host, which still satisfies the degree hypothesis with $\epsilon/2$ and has expected isolate count $\lambda_n+o(1)$ uniformly. For $q=o(1)$ this follows by the factor $(1-q)^{-r}=1+o(1)$ and $\max_v\pi_v=o(1)$, while for $q$ bounded below both means vanish exponentially. The same observations give the sum of the isolation probabilities as $\lambda_n^r/r!+o(1)$. The group on isolation of $S$ is the remaining group plus $\mathbb Z^r$, by splitting off the free coordinates using any one remaining vertex. Apply (1) on the deleted hosts and sum. All asymptotics here are uniform over fixed-size deletions since the proof applies to any sequence of them.

Bonferroni inequalities weighted by the nonnegative Hom count now give
$$
 \mathbb E[\mathbf1_{J=0}|\operatorname{Hom}(X,H)|]\to M_H e^{-\lambda}
$$
by taking finite alternating sums in (3) and then increasing their length. With trivial $H$ this gives $\Pr(J=0)\to e^{-\lambda}$. Conditional on $J=0$, Hom moments therefore tend to $M_H$. Splitting according to the image and inducting over subgroups gives limiting surjection moments $|\bigwedge^2 H|$ for every finite abelian $H$.

Apply [Wood, Theorems 1.2 and 8.3 and Corollaries 9.1–9.2](https://arxiv.org/abs/1402.5149) to this conditional law, comparing with Wood's constant-probability model. For each fixed modulus the reductions converge to those of the independent symmetric laws. For a finite nonempty prime set, reduction modulo $\prod_{p\in\mathcal P}p^a$ detects any specified tuple of groups of exponents strictly below $p^a$, and excludes a free summand for such a tuple. The limiting probabilities of these finite tuples sum to one. Hence the probability of positive free rank given $J=0$ tends to zero and convergence on the tuples is in total variation. If the requested set is empty, use one auxiliary prime here. The free rank is the number of components minus one by the Laplacian rank formula. This proves conditional connectivity as well.

Finally, uniformly on fixed-size sets $S$, the probability of $I=S$ is
$$
 (1-q)^{-e_{G_n}(S)}\prod_{v\in S}\pi_v\,(e^{-\lambda_n}+o(1)).
$$
Indeed the remaining graph must have no isolates. For $q=o(1)$ this agrees to uniform relative error $o(1)$ with the independent experiment since $\sum_v\pi_v^2=o(1)$. For $q$ bounded below only $S=\varnothing$ matters. Both size distributions are tight by their bounded means. Conditional on $I=S$ the deleted-graph result applies uniformly, and the torsion is unchanged by the free summands. Summing and using the subsequence principle proves the claimed joint law.

**Scope.** This proof uses finite-prime-set convergence throughout. It gives no global law on all primes or assertion of a canonical pairing distribution. Searches for critical-window and deterministic-host sandpile results, including the JLY preprint, related arXiv listings, GitHub and Zenodo, revealed no matching theorem. These checks do not establish priority.

[Supplementary check](supporting/algebranew/check_window.py) compares (2) for $H=\mathbb Z/2$ with direct Laplacian enumeration for complete hosts and hosts missing a matching on four through six vertices. It also checks the exact deletion identity underlying (3) for $r=1,2,3$ on each input.

## Prior work and what is new

*Added in the verification campaign (December 2026); see the [review report](../../review/reports/r002.md), section 5.*

Ingredients that are not new:

- **The limiting law and the moment method.** Wood, *The distribution of sandpile groups of random graphs*, J. Amer. Math. Soc. 30 (2017), [arXiv:1402.5149](https://arxiv.org/abs/1402.5149): Theorem 1.1 (the symmetric law, constant $q$), Theorem 1.2 (surjection moments $|\wedge^2 G|$), Theorem 8.3 (moments $|\wedge^2 G|$ determine the laws of $X\otimes\mathbb Z/a\mathbb Z$, for random finitely generated abelian groups), Corollaries 9.1–9.2 (finite prime sets, independence over primes). Section 5 uses Theorem 8.3 with Wood's $G(n,1/2)$ model as the comparison sequence.
- **The Fourier/Hom-moment framework.** Jung, Lee and Yu, *Sharp threshold for universality of cokernels of classical random matrix models over the p-adic integers*, [arXiv:2603.12879](https://arxiv.org/abs/2603.12879) (March 2026): Hom-moments instead of Sur-moments, the main term counted by maximal isotropic subgroups (their Section 3), and the entropy-type error analysis (their Section 4). Their Theorems 1.7 and 1.10 give Wood's law for $G(n,\beta_n)$ with $\beta_n\in[c\log n/n,1-c\log n/n]$, $c>1$; their Remark 1.8 relates the threshold to connectivity and their Section 5 (Proposition 5.1) shows failure at $c=1$ through zero columns. For the complete host and $q=c\log n/n\le1/2$ with $c>1$ one has $\lambda_n\to0$, so the Theorem above contains their Theorem 1.7 in that range.
- **Isolated vertices and connectivity.** The Poisson limit of the number of isolated vertices and $\Pr(\text{connected})\to e^{-e^{-c}}$ at $q=(\log n+c)/n$ are classical (Erdős–Rényi; see Bollobás, *Random Graphs*, 2nd ed., Theorem 7.3, as cited by Jung–Lee–Yu). For random subgraphs of hosts with minimum degree at least $(1/2+\epsilon)n$, Johansson, *On Hamilton cycles in Erdős–Rényi subgraphs of large graphs*, Random Structures Algorithms 57 (2020), [arXiv:1811.03501](https://arxiv.org/abs/1811.03501), proves the corresponding hitting-time and threshold statements for Hamiltonicity (see also Krivelevich, Lee and Sudakov, [arXiv:1201.2202](https://arxiv.org/abs/1201.2202)); the connectivity part of the Theorem is of the same kind and is not claimed as new here.
- **Additive endpoints in neighbouring models.** Shen, [arXiv:2609.01413](https://arxiv.org/abs/2609.01413), proves universality under $n\alpha_n-\log n\to+\infty$ for nonsymmetric matrices over $\mathbb F_p$ (rational canonical forms), resolving the additive endpoint left open by Lee, [arXiv:2511.13070](https://arxiv.org/abs/2511.13070) ($c>1$); Shen, [arXiv:2612.14187](https://arxiv.org/abs/2612.14187) (9 December 2026), treats additive thresholds for $p$-adic root statistics. Neither treats symmetric matrices, Laplacians or the window $\lambda_n=O(1)$. Non-identically balanced (nonsymmetric) models appear in Lee and Park, [arXiv:2606.02180](https://arxiv.org/abs/2606.02180). Nguyen and Wood, [arXiv:2210.08526](https://arxiv.org/abs/2210.08526), list sparse random graphs as an open direction in their concluding remarks.

What this writeup adds: the joint limit of the isolated set and the finite-prime part of the sandpile group throughout the additive window $\lambda_n=O(1)$, including the endpoint $\lambda_n\to0$ that Jung–Lee–Yu's $c>1$ condition does not reach, with the isolated vertices asymptotically independent of a Wood-distributed finite part; and the extension from the complete host to arbitrary deterministic hosts of minimum degree $(1/2+\epsilon)n$, for which Section 3 replaces the complete-host counting by a pruning argument. No earlier statement of these was found (searches recorded in the report); this is a negative search result, not a priority claim.

## Reproducibility

*Added in the verification campaign.* The proof uses no computation. The bundled script is a sanity check only (`SANITY-ONLY`): it verifies the exact finite-$n$ identity (2) for $H=\mathbb Z/2$ and the exact deletion identity behind (3) for $r=1,2,3$, on $K_n$ and on $K_n$ minus a matching, $n=4,5,6$, edge probabilities $1/2,1/3,1/5$, in exact integer arithmetic. It does not test any limit.

```
python3 projects/random-sandpiles-and-smith-laws/supporting/algebranew/check_window.py
```

Python 3, standard library only. Expected output, in about 0.3 s:

```
18 exact Fourier and 54 weighted isolation checks passed
```
