# The Sylow 2-subgroup of the sandpile group of a random bipartite graph

Research draft, 12 December 2026. This argument uses a restricted moment theorem of Singhal. The new step for the conjecture is to retain degree parity **inside** that moment computation. Section 3 gives a stronger result retaining both degree vectors. Section 5 shows why knowing the rank distribution separately would be insufficient.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r092.md)

## 1. Statement

Let $1/2<\alpha\le1$, $m=\lceil\alpha n\rceil$, $N=n+m$. Take the Laplacian $L$ of the complete bipartite graph with independent identically distributed edge weights in $\mathbb Z_2$, each parity having positive probability, with a fixed law. Put
$$
 X=\ker(\mathbb Z_2^N\xrightarrow{\sum}\mathbb Z_2)/\operatorname{im} L,
 \qquad r(X)=\dim_{\mathbb F_2} X/2X.
$$
Write $P$ for the limiting Haar symmetric matrix cokernel law $P^{\rm Sym}_{\infty,2}$, given in [Fulman, Kaplan, Singhal and Warnaar (FKSW), (1.1)](https://arxiv.org/abs/2607.08607v1).

**Theorem.** In total variation on isomorphism classes,
$$
 X\Longrightarrow \nu(G)=2^{r(G)-1} P(G).
$$
See also [Singhal’s thesis, Conjecture 3.1.3](https://escholarship.org/uc/item/3f60f3nf). Taking Bernoulli weights of any fixed parameter in $(0,1)$ proves the remaining case of FKSW Conjecture 1.3. Indeed the graph is connected with high probability (each pair on one side has a common neighbor and no vertex is isolated, by a union bound), and then $X$ is its sandpile group's Sylow 2-subgroup. [Singhal (S)](https://arxiv.org/abs/2607.10056v1) proved the odd prime case and the 2-rank law.

**Joint version.** Fix $a\ge1$, put $R=\mathbb Z/2^a$, and let $D$ record all weighted degrees on both sides modulo $2^a$. Sample $d$ uniformly from
$$
 \mathcal D=\{d\in R^{N}:\sum_{i\text{ left}}d_i=\sum_{j\text{ right}}d_j\}.
$$
Set $b(d)=N-1-\sum_{i\text{ left}}d_i\pmod2$. Sample $G$ from
$$
 \nu_{b(d)}(G)=\mathbf1_{r(G)\equiv b(d)\pmod2}2^{r(G)} P(G).
$$
Then the laws of $(D,X)$ and $(d,G)$ differ by $o(1)$ in total variation. In particular this describes conditional distributions on average over the degree vectors.

By FKSW Theorem 1.10 with $k=1$ and the two endpoint parameters, both $\nu_b$ are probability laws with identical moments
$$
 M(H)=\mathbb E_{\nu_b}\#\operatorname{Sur}(G,H)
      =2^{r(H)}|\wedge^2 H|
$$
for every finite abelian 2-group $H$. Their average is $\nu$. S Proposition 7.2 gives $r(X)\equiv b(D)$ exactly.

## 2. Short route for the original conjecture

Fix $0<\rho<\alpha-1/2$. Let $E$ be the event that fewer than $(1/2+\rho)n$ left degrees are even. By S Lemma 9.8 and Proposition 2.3,
$$
 \Pr(E)\to1,\qquad
 \mathbb E[\mathbf1_E\#\operatorname{Sur}(X,H)]\to M(H). \tag{1}
$$
This restriction matters because unconditioned moments can diverge.

Label each vertex by an element of $H$, writing $F$ for the induced map from $\mathbb Z_2^N$. Call a labeling full if each element appears at least $1/(2|H|)$ of the time on each side. All but an exponentially small fraction of labelings are full by binomial concentration. They restrict to surjections on the sum-zero module, and $FL=0$ makes these descend to $X$. Every surjection from $X$ has exactly $|H|$ extensions $F$ satisfying $FL=0$, differing by constant translations, which preserve fullness.

For a full labeling and any vector $t$ of left degree parities, S Proposition 6.2 with translated image $H$ and distance fraction $1/(2|H|)$ gives
$$
 \Pr(FL=0,\ D_{\rm left}\bmod2=t)
 =\frac{|H|M(H)+O(e^{-cn})}{|H|^N 2^n}.
$$
Indeed deleting fewer labels than the distance leaves all elements present. The uniform vector $t$ satisfies $E$ with probability tending to one and has fair total parity. Summing and dividing by $|H|$, full labelings contribute $M(H)/2+o(1)$ to (1) on each rank parity. Positivity and (1) force all other contributions on $E$ to be $o(1)$. Thus conditioned on $E$ and either rank parity the moments converge to $M(H)$. Section 4 identifies these two conditional laws, proving the theorem.

## 3. Both vectors of degree residues

We prove the stronger version using (1) and a direct Fourier computation. For fixed $H$, denote by $Y_H$ the surjection count coming from full labelings. We show
$$
 \mathbb E[Y_H\mathbf1_{D=d}]
   =\frac{M(H)+o(1)}{|\mathcal D|} \tag{2}
$$
uniformly when at least $n/4$ left entries of $d\in\mathcal D$ are odd. For all other $d\in\mathcal D$ the numerator is bounded. The same calculation with trivial $H$ gives $\Pr(D=d)=(1+o(1))/|\mathcal D|$ uniformly for every $d$.

Use additive characters valued in $\mathbb Q/\mathbb Z$ and write $e(x)=\exp(2\pi i x)$. For a full labeling and left label $g$, right label $h$, the output $(FL,D)$ from a unit edge weight has coordinates $g-h,h-g$ and $1,1$ at the endpoints, up to the harmless global Laplacian sign convention. A dual assignment gives each left vertex a pair $(\phi,u)\in\widehat H\times\widehat R$ and each right vertex a pair $(\psi,v)$ in the same alphabet. The phase on this edge is
$$
 (\phi-\psi)(g-h)+u(1)+v(1).
$$
Let $K$ be the assignments making every edge phase zero. Such assignments are constant within each label on each side. Indeed comparison against all opposite labels first determines the degree character by the equal-label test, then determines the group character by all differences. In particular $K$ depends only on the two copies of the label set. We have $v_g=-u_g$.

Fourier inversion gives, uniformly,
$$
 \Pr(FL=0,D=d)=
 \frac{\sum_{K} e(-\sum_{i\text{ left}} u_{g_i}(d_i)+\sum_{j\text{ right}}u_{h_j}(d_j))+O(e^{-cn})}
 {(|H||R|)^N}. \tag{3}
$$
To check the error, any nonzero edge phase has expectation in modulus at most some $\theta<1$ after multiplication by the weight and exponentiation. The possible phases form a finite set of dyadic fractions, and opposite weight parities yield distinct values at each nonzero phase. In each label class on each side choose a most frequent dual pair. Each such pair occurs $\gg n$ times. If two selected opposite pairs yield a nonzero phase, the assignment costs $\theta^{\Omega(n^2)}$, beating all exponentially many assignments. Otherwise the selected pairs give a member of $K$. Every vertex deviating from its selected pair conflicts with some opposite selected class by the same uniqueness test. These edges have just one deviating endpoint, so $s$ deviations cost at most $\theta^{c'ns}$. Summing over the bounded number of selected patterns and at most $\binom Ns (|H||R|)^s$ choices gives the stated error.

Average the numerator over uniform independent labels, keeping just full labelings. Since the pattern set $K$ is fixed and bounded, we can instead average the displayed character sum over all labelings with exponentially small error. Any pattern with nonconstant $u_g$ has exponentially small average for the $d$ of (2). At each odd entry, multiplication by that entry is a unit operation, so the character values being averaged are not all identical. For constant $u_g$ the phase is zero on $\mathcal D$.

There are $|R||H|M(H)$ such constant patterns. To see this, remove the $|R|$ choices of common degree character. The remaining equation is $(\phi_g-\psi_h)(g-h)=0$. Taking $h=0$ and $g=0$ in turn and substituting back gives
$$
 B(g,h)=(\phi_g-\phi_0)(h)=-(\psi_h-\psi_0)(g),
 \qquad B(g,g)=(\psi_0-\phi_0)(g).
$$
Thus $B$ is biadditive and its diagonal is additive, equivalently $B(g,h)=-B(h,g)$. Conversely any such form and arbitrary $\phi_0$ reconstruct the pattern. The forms number $M(H)$ since they are characters of the tensor square modulo $g\otimes h+h\otimes g$ (S Section 2.2 defines this quotient $\Delta^2H$ and notes $|\Delta^2H|=M(H)$ at $p=2$; the resulting count $|H|\,|\Delta^2H|$ of patterns is S Proposition 4.1(2), proved in S Section 4.2).

Multiplying (3) after averaging by $|H|^{N-1}$ now proves (2), since $|\mathcal D|=|R|^{N-1}$. For trivial $H$ all patterns have constant degree character as asserted.

Under uniform $d$ the left coordinates are independent uniform, so $E$ and the odd-count cutoff hold with probability tending to one. Hence (2) exhausts (1). In particular
$$
 \mathbb E_D\left|\mathbb E[\mathbf1_E\#\operatorname{Sur}(X,H)\mid D]-M(H)\right|\longrightarrow0. \tag{4}
$$
Indeed full contributions converge in this sense by the uniform bounds, and the remaining nonnegative contributions tend to zero in mean.

For either parity $b$, if conditional total variation from $\nu_b$ failed to tend to zero in probability on $b(D)=b$, one could pass to a subsequence and choose deterministic values of $D$ there with a fixed positive discrepancy, satisfying $E$ and with the conditional moments converging for every $H$. This follows by (4) and diagonal selection over the countable targets, using that $E$ depends on $D$. Section 4 rules this out. The discrepancy is bounded by one, so convergence holds in mean. Together with uniformity of $D$ this proves the joint version.

## 4. Determinacy on a single rank parity

This is the fixed-parity method of [Mészáros, Section 8](https://arxiv.org/abs/1806.03736v4). We include an argument covering either parity.

Suppose finitely generated $\mathbb Z_2$-modules $X_n$ have ranks of parity $b$ and their surjection moments converge to $M(H)$ for every target. Homomorphism moments converge too, by summing surjections over subgroups. For each fixed $l$ record
$$
 x_i=\dim_{\mathbb F_2}2^{i-1} X_n/2^i X_n,\qquad 1\le i\le l.
$$
This nonincreasing vector is tight by bounded $\mathbb E 2^{x_1}$. On every subsequential limit the Hom moments are those of $\nu_b$, by uniform integrability (squares use target $H\oplus H$). They are expectations of $2^{x\cdot y}$ for every nonincreasing nonnegative integer vector $y$, by taking a target with those successive dimensions, killed by $2^l$. The surjection moments to elementary groups thus agree as well. In either limit law the probability at $x_1=r$ is at most
$$
 M(\mathbb F_2^r)/|\operatorname{GL}_r(\mathbb F_2)|\ll 2^{-\binom r2}.
$$

Let $\delta(x)$ be the difference of the subsequential and proposed laws on these vectors. For fixed tail $y_2,\ldots,y_l$ define
$$
 f(z)=\sum_x\delta(x)z^{x_1}2^{\sum_{i=2}^l x_i y_i}.
$$
By the rank bound this is entire, with maximum modulus on $|z|=2^t$ at most $2^{t^2/2+O_y(t+1)}$ for $t\ge0$, by completing the square. It vanishes at $2^k$ for every integer $k\ge y_2$ (use zero as threshold for $l=1$), hence also at $-2^k$ by fixed parity. If nonzero, after dividing off its zero at the origin, Jensen's formula gives log-base-two maximum modulus at least $2\sum_{y_2\le k<t}(t-k)+O(1)=t^2+O_y(t+1)$ for the resulting function. This contradicts the upper bound.

Thus at fixed $x_1=r$ every tail transform vanishes. The points $(2^{x_2},2^{x_2+x_3},\ldots,2^{x_2+\cdots+x_l})$ are distinct on this finite slice, and arbitrary monomials in them give exactly the allowed tail transforms. Polynomial interpolation forces $\delta=0$. This gives convergence for every $l$. A finite group killed by $2^{l-1}$ is identified exactly by its first $l$ dimensions, including $x_l=0$. Since $\nu_b$ has total mass one on finite groups, pointwise convergence there implies total variation convergence.

## 5. The separate rank law is insufficient

S p. 10 suggests that (1) together with asymptotically fair rank parity may already characterize the group law. Even prescribing the **whole** rank distribution leaves an infinite-dimensional ambiguity.

Put $q=1/2$, $c_t=(-1)^t q^{\binom t2}/\prod_{j=1}^t(1-q^j)$, and $A_{t,j}=\mathbb F_2^t\oplus\mathbb Z/2^j$. For any $j\ge2$ consider the signed measure
$$
 \sigma_j=\sum_{t\ge0}q^t c_t(\delta_{A_{t,j}}-\delta_{A_{t,1}}).
$$
It vanishes on each rank event. Its Hom moment against $H$ of rank $k$ equals
$$
 (|H[2^j]|-|H[2]|)\sum_{t\ge0} c_t(2^{k-1})^t=0.
$$
Indeed for $k=0$ the prefactor vanishes. For $k\ge1$ the entire series $C(z)=\sum c_t z^t$ satisfies $C(z)=(1-z)C(qz)$ by its coefficient recursion, so $C(2^{k-1})=0$. Induction over subgroups gives zero surjection moments too.

FKSW (1.1) gives $\nu(A_{t,j})\gg_j q^{\binom{t+1}2}$ for each fixed $j\ge1$, since the partition $(j,1^t)$ has $n(\lambda)=\binom{t+1}2$ and size $t+j$. Meanwhile $q^t|c_t|\ll q^{\binom{t+1}2}$. Consequently arbitrary sufficiently small finite linear combinations of the $\sigma_j$ may be added to $\nu$ while preserving nonnegativity. They are linearly independent by their distinct higher exponents. This explains the need for the extra information extracted in Section 2.

## Prior work and what is new

- **Source.** The theorem is the $p=2$ case of [FKSW, Conjecture 1.3](https://arxiv.org/abs/2607.08607v1) (posed for every prime $p$, $1/p<\alpha\le1$, $0<u<1$; the $p=2$ law is $2^{l(\lambda)-1}P^{\rm Sym}_{\infty,2}(\lambda)$, equal to $\nu$ above). The two laws $\nu_0,\nu_1$ are the endpoint members $\alpha=\pm1$ of the family $P^{M,(1)}_{2,\alpha}$ of FKSW Section 1.5, whose common moments are FKSW Theorem 1.10.
- **Imported from [Singhal (S)](https://arxiv.org/abs/2607.10056v1)** (arXiv v1, 11 July 2026, ε-balanced weights, which at $p=2$ means both parities have positive probability): the restricted moments (Proposition 2.3, valid for all $p$, with Lemma 9.8 for $\Pr(E)\to1$); the main-term estimate for codes uniformly in the degree-parity vector (Proposition 6.2); the exact rank-parity identity (Proposition 7.2); the pattern count (Proposition 4.1(2)). S proves the odd-prime case (Theorems 1.4 and 1.7) and the 2-rank law (Theorems 1.6 and 1.8, via Proposition 2.6 and Corollary 2.12 of Wood's ICM survey, arXiv:2301.09687, as cited by S), and states on p. 10 that it could not decide whether these data determine the law at $p=2$. The Fourier set-up of Section 3 follows S Sections 2.4–2.5 and Wood (arXiv:1402.5149).
- **Fixed-parity determinacy.** [Mészáros, Theorem 8.7 and Lemma 8.3(1)](https://arxiv.org/abs/1806.03736v4) proves the analogous determinacy for odd rank (moments $2^{r(H)}|\wedge^2H|$, groups of exponent dividing $a$), by interpolating with an entire function vanishing at $2^j$ for odd $j>b_1$. Section 4 gives a self-contained Jensen-formula version for either parity.
- **Section 5** uses Euler's identity $\sum_t c_t z^t=(z;q)_\infty$ (the $q$-binomial theorem).
- **What is new here.** Splitting Singhal's restricted moment by the degree-parity vector, so that each rank parity separately has moments $M(H)$, and the fixed-parity determinacy for both parities, which together prove the $p=2$ case; the joint law with all degree residues modulo $2^a$ (Section 3); and the construction of Section 5 showing that the moments and the whole rank law do not determine the group law, which answers the question raised on S p. 10 in the negative. No earlier statement of these was found (see the review report).

## Reproducibility

The proof does not use computation; `supporting/algebranew/check.py` is a sanity check (role ⚙️). Run from the repository root with Python 3 and the standard library only:

```
python3 projects/random-sandpiles-and-smith-laws/supporting/algebranew/check.py
```

It prints fifteen lines `<moduli> <degree modulus> normalized patterns <#> constant <#>`, the last being `(2, 4) 8 normalized patterns 2048 constant 64`, and exits 0 (about 2–4 s). Each `constant` value equals $|H|\,M(H)$, the count of Section 3 after removing the common degree character.

## Scope of the checks

This proof takes S Proposition 2.3 and the FKSW moment formulas as inputs. Section 2 also uses S Proposition 6.2, while Section 3 supplies its own Fourier calculation. We used the cited arXiv versions. Searches for the two source identifiers and bipartite sandpile groups in GitHub and Zenodo, a subject search on arXiv, an OpenAlex citation check and local comparisons did not identify a previous solution. [The authors' GitHub repository](https://github.com/DDeepuS/Sandpile_group_Bipartite_graph) contains numerical evidence. Indexing gaps and unpublished proofs are possible. We make no claim at the critical ratio or for the canonical pairing.

[Finite checks](supporting/algebranew/check.py) enumerate the Fourier patterns of Section 3 on five targets of orders two through eight, each with degree moduli two, four and eight. They verify the constant-pattern counts in all fifteen cases and the first fifty coefficient identities for Section 5. They do not test the asymptotic bounds.
