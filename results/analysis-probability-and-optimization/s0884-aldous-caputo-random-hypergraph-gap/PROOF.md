# Exact Aldous–Caputo gap in sparse random bounded-rank hypergraphs

**Theorem.** Fix \(R\ge2\). On \([n]\) take independent random rates \(0\le W_B\le1\) for all subsets \(B\) of sizes \(2,\ldots,R\), with means \(q_r=\mathbb EW_B\) depending only on \(r=|B|\) (the distributions need not coincide). Put
\[
 \mu=\sum_{r=2}^R q_r\binom nr\,\frac{r-1}{n-1}.
\]
There is a constant \(C_R\) such that if \(\mu\ge C_R\log n\), with probability tending to one the hypergraph interchange spectral gap is **exactly** the one-particle spectral gap, and every nontrivial irrep other than \((n-1,1)\) has strictly larger bottom energy. In particular for every fixed \(r\ge3\), the independent binomial \(r\)-uniform hypergraph has the Aldous–Caputo property with high probability whenever
\(p\ge C'_r\log n/n^{r-1}\). This is the connectivity-order scale up to a constant factor; we do not claim the sharp constant or the entire connected regime. The result concerns random bounded-rank hypergraphs, not the full deterministic conjecture.

We use Caputo's uniform-random-shuffle-at-each-hyperedge process and its associated one-particle walk as in [Alon–Kozma–Puder, Conjecture 1.2](https://arxiv.org/pdf/2311.02505#page=3). The problem is recorded as [Piras (2010), Conjecture 3, also discussed by Alon–Puder (2026), Conjecture 1.2](https://arxiv.org/pdf/2603.00353#page=5). The older deterministic mean-field result alone does not provide a stability statement for independent random sets of edges; the proof here uses the mean-field gap **separation by irrep** and dimension-sensitive concentration.

## 1. Mean energies grow with first-row defect

For a unitary irrep \(\rho_\lambda\) of \(S_n\), write \(P_B^\lambda=|S_B|^{-1}\sum_{\sigma\in S_B}\rho_\lambda(\sigma)\), the orthogonal projection onto \(S_B\)-invariants. The positive Laplacian is \(L_\lambda=\sum_B W_B(I-P_B^\lambda)\). Its expectation \(\mu_\lambda I\) is central by the assumption on the means. For complete \(r\)-uniform rates write \(\mu_{\lambda,r}\) for the scalar, so \(\mu_\lambda=\sum_r q_r\mu_{\lambda,r}\). In the standard representation the \(B\)-complement to the invariants is the \((r-1)\)-dimensional space of vectors supported on \(B\) with coordinate sum zero, whence \(\mu_{(n-1,1),r}=\binom nr(r-1)/(n-1)\) and \(\mu_{(n-1,1)}=\mu\).

Put \(k=n-\lambda_1\). On every \(B\) of size \(r\),
\[
 I-P_B^\lambda \succeq
     \frac1{r(r-1)}\sum_{\{i,j\}\subset B}(I-\rho_\lambda((ij))).
 \tag{2}
\]
Indeed the sum is positive, has precisely the kernel of \(I-P_B^\lambda\) (invariance under all the transpositions of \(S_B\)), and has norm at most \(2\binom r2\). The symmetric-group transposition class sum has scalar \(c_\lambda=\sum_{(i,j)\in\lambda}(j-i)\) in \(\rho_\lambda\), the usual content formula (sum the Jucys–Murphy eigenvalues). Also
\[
 c_\lambda\le\frac{\sum_i\lambda_i^2-n}{2}
             \le\frac{n(n-k)-n}{2},
 \qquad \binom n2-c_\lambda\ge nk/2.
\]
Summing (2) and using \(\binom{n-2}{r-2}/[r(r-1)]=\binom nr/[n(n-1)]\) gives, for all \(k\),
\[
 \mu_{\lambda,r}\ge\frac{k}{2(r-1)}\,\mu_{(n-1,1),r},
 \qquad \mu_\lambda\ge\frac{k}{2(R-1)}\mu.
 \tag{3}
\]

At each fixed \(k\) there is the sharper asymptotic
\[
 \frac{\mu_{\lambda,r}}{\mu_{(n-1,1),r}}=k+O_{k,R}(n^{-1}).
 \tag{4}
\]
Indeed \(\dim (\rho_\lambda)^{S_r}/\dim\rho_\lambda\) is the probability that the entries \(1,\ldots,r\) are all in the first row of a uniform standard Young tableau of shape \(\lambda\), by ordinary symmetric-group branching down to \(S_r\). Write \(\lambda=(n-k,\nu)\) for the tail shape. Before enforcing column comparisons with the top row, choose \(k\) labels uniformly from \(\{2,\ldots,n\}\) for \(\nu\), fill it by an independently uniformly chosen standard tableau after relabeling, and place the complementary labels in order in the top row. This produces a uniform sample of valid tableaux after rejecting any bad column comparison. (The entry \(1\) is necessarily in the top row.) If at most one chosen label is at most \(2k\), no comparison fails: that label, if present, is the minimum lower label and sits at its top-left slot above which is \(1\); all other lower labels exceed \(2k\), while the first \(k\) top-row labels are at most \(k+1\). All deeper comparisons within \(\nu\) were already imposed. Thus the rejection probability is \(O_k(n^{-2})\), by a union bound on pairs of early chosen labels. Before rejection the probability some entry \(2,\ldots,r\) is in the lower part is
\[
 1-\frac{\binom{n-r}{k}}{\binom{n-1}{k}}
   =\frac{k(r-1)}{n}+O_{k,R}(n^{-2}).
\]
Conditioning on validity changes it by \(O_k(n^{-2})\). Multiplying by \(\binom nr\) gives (4). In particular (3) for \(k\ge3(R-1)\) and (4) for the finitely many smaller defects show that, for all sufficiently large \(n\) depending on \(R\), every \(\lambda\ne(n),(n-1,1)\) has
\[
 \mu_\lambda\ge \tfrac32\mu .
 \tag{5}
\]
The same proof works for arbitrary nonnegative combinations of the complete \(r\)-uniform rates.

## 2. Dimension-sensitive concentration

The dimension of every irrep of first-row defect \(k\) is at most \(n^k\): its restriction to \(S_{n-k}\) includes the trivial representation by deleting the \(k\) boxes off its top row in a valid sequence, so it occurs in \(\operatorname{Ind}_{S_{n-k}}^{S_n}\mathbf 1\), of dimension \(n(n-1)\cdots(n-k+1)\). There are at most \(2^k\) possible tail partitions \(\nu\). For each individual representation, the summands \(W_B(I-P_B^\lambda)\) are independent positive semidefinite matrices of norm at most one. [Tropp, matrix Chernoff, Corollary 5.2](https://arxiv.org/abs/1004.4389) gives
\[
 \Pr\{\lambda_{\min}(L_\lambda)<(5/6)\mu_\lambda\}
 \le (\dim\rho_\lambda)\exp(-\mu_\lambda/72).
\]
Using (3), the union bound over \(k\ge2\) is bounded by
\[
 \sum_{k\ge2}2^k n^k
       \exp\!\left(-\frac{k\mu}{144(R-1)}\right)=o(1)
\]
if \(C_R\) is sufficiently large. Thus with high probability (5) implies that all these bottom energies are at least \(5\mu/4\). A matrix Chernoff lower and upper bound on the standard block itself puts its spectrum in \([7\mu/8,9\mu/8]\) with high probability, since its dimension is \(n-1\), its mean is \(\mu I\), and \(\mu\ge C_R\log n\); one can choose, for example, \(C_R=1024R\) in these concentration steps. In particular the one-particle graph is connected (its standard block has no zero); the supported subgroups generate \(S_n\), since all their internal transpositions generate the transpositions of that one-particle graph. Taking the minimum over nontrivial irreps gives exactly the standard minimum, with the advertised strict separation. This is an exact identity of sample gaps on the high-probability event, not just asymptotic equivalence.

## 3. Priority and limits

For \(r=2\) the deterministic Aldous theorem already applies; the new conclusion there is only the high-probability strict block separation proved by this argument. For \(r\ge3\) the sparse random conclusion is outside the deterministic cases highlighted in [Alon–Kozma–Puder (2025)](https://arxiv.org/abs/2311.02505) (including a common core with at most two extra vertices, selected hyperedge trees, very large edges) and the earlier deterministic mean-field theorem of Bristiel–Caputo. It is not a claim that the edges are equal-rate conditionally or almost regular deterministically. The recent [Caputo–Quattropani–Sau, arXiv:2609.10450](https://arxiv.org/abs/2609.10450) concerns KMP/Dirichlet exchange and a one- or two-particle polynomial reduction, not here a one-particle gap for the interchange of distinct labels. Targeted searches for the random bounded-rank interchange statement and the connectivity-order binomial case did not locate an identical result.