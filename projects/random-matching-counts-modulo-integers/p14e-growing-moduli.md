# Sparse inputs for hypergraph matching counts

**Supplement to the [residue law draft](p14a-matching-residues.md).** We retain its notation and use its field estimates with explicit dependence on the character bound. This supplement concerns $r\ge3$ only.

**Theorem.** Fix the edge profile $b$ with $r=\sum b_j\ge3$, and a finite nonzero commutative ring $R$ with identity. On parts of sizes $nb_j$, let the allowed edge weights be independent and satisfy

$$
\sup_e\sup_{\chi\ne 1}|\mathbb E\chi(X_e)|\le 1-\epsilon,
\qquad 0<\epsilon=\epsilon_n\le1,
\qquad \epsilon\sqrt n/\log n\longrightarrow\infty.
$$

Here $\chi$ ranges over additive characters of $R$. Then the weighted perfect matching sum satisfies

$$
d_{\rm TV}(\mathcal L(Z_n),\operatorname{Unif}(R))
=O_{b,R}\left(\frac{\log n}{\epsilon\sqrt n}\right).
$$

In particular, suppose the edges are present with independent probabilities $p_e$ and $\min_e\min(p_e,1-p_e)\sqrt n/\log n\to\infty$. The number of perfect matchings then becomes uniform modulo every fixed integer $M\ge2$. Indeed for $R=\mathbb Z/M\mathbb Z$ and $X_e$ the edge indicator,

$$
|\mathbb E\chi(X_e)|^2=1-2p_e(1-p_e)(1-\operatorname{Re}\chi(1)).
$$

This does not approach the threshold for existence of a perfect matching for general $r$. The gain comes from using whole stars of edges for the last two random families. Each has order $n^{r-1}$, so for $r\ge3$ even after removing a small exceptional set many different restrictions can be used.

## 1. Quantitative field recurrence

Work in a residue field $K$ of order $q$. Fix the original $n$ and use the same $\epsilon_n$ throughout all smaller models $(m,k)$ of the main proof. The atom bound can be taken to be $\eta=1-\epsilon/2$. Fusion and deletion preserve the character bound. We will prove, for $n/2\le m\le n$, $k\ge 1$,

$$
\gamma(m,k)\le \alpha\gamma(m-1,k)+(1-\alpha)\gamma(m-1,k+1)+O(n^{-1}),
\qquad \alpha=1-n^{-1/2}. \tag{S1}
$$

In (3) of the main proof, apply the mixing argument to **all** the columns $u_L$. Their number $N$ is at least $c_b n^{r-1}$ since each part has order at least $n/2$ before removing the center vertex and the chosen profile has size $r-1$. If $s=\dim U>10\epsilon^{-1}\log n$, pivoting gives $P\le n^{-5}$. Otherwise we use a point probability bound in place of total variation. Stop when every hyperplane of the retained span $W$ misses at least $5\epsilon^{-1}\log n$ columns. Write $w=\dim W$. The number of discarded columns is at most

$$
B=50\epsilon^{-2}\log^2 n=o(n),
$$

since each batch decreases the dimension. Every nontrivial character on $W$ has bias at most $(1-\epsilon)^{5\epsilon^{-1}\log n}\le n^{-5}$ on the retained sum. By Fourier inversion every single point has mass at most

$$
q^{-w}\left(1+(q^w-1)n^{-5}\right)\le q^{-w}+n^{-5}.
$$

In particular no factor exponential in the rank is needed for this estimate.

If a part is repeated, average the definition of $D$ in Section 3 of the main proof over uniform $S$ of profile $a$ outside $v$. First choosing $S$ and then a uniform available target vertex $i$ yields a uniform column of (3), since each column has $a_t+1$ representations. For tensors use $D$ of Section 4 unchanged. In both cases $\mathbb E D\le1/m+\gamma(m-1,k)$. If $W\ne U$, the proportion of indices retained for each fixed choice of the auxiliary vertices has mean at least $1-2B/N$. For tensors require both columns in the difference to be retained. By Cauchy–Schwarz as in Section 4,

$$
D\ge(1-2B/N)^2q^{-w},\qquad
P\le(1-\epsilon/2)q^{-w}+O(n^{-4}).
$$

Since $B/N=o(\epsilon)$ and $n^{-1/2}=o(\epsilon)$, we have $P\le\alpha D+O(n^{-4})$.

Suppose $G\ne0$ and $W=U$. For a repeated part, each fixed $S$ gives columns spanning a proper subspace of $U$. This follows from the extra column in Section 3 when some $z_i\ne0$, and otherwise from $s\ge k+1$. Thus $D\ge q^{1-s}$ and $P\le q^{-s}+O(n^{-4})$. For tensors the last part of Section 4 uses just $P\le q^{-s}+O(n^{-4})$ and the deterministic symmetry identity. It gives $P\le(1-m^{-1/2})D+O(m^{-1})$. Combining all cases and treating $G=0$ separately proves (S1).

Iterate from any $m_0\in[3n/4,n]$ for $T=\lceil 12\epsilon^{-1}\sqrt n\log n\rceil=o(n)$ steps. By the geometric bound (4) of the main proof the terminal contribution is at most

$$
\frac{2}{\epsilon}\left(1-\frac{\epsilon}{2\sqrt n}\right)^T\le 2n^{-6}/\epsilon.
$$

The accumulated error is $O(T/n)$, so uniformly in $k\ge1$,

$$
\gamma(m_0,k)=O_{b,q}\left(\frac{\log n}{\epsilon\sqrt n}\right). \tag{S2}
$$

## 2. Two stars

For a fixed nontrivial output character choose $K=R/\mathfrak m$ as in Section 5 of the main proof. Choose distinct centers $v_1,v_2$ in part $d$. For every $L$ of profile $b-e_d$ outside the two centers write

$$
Y_L=X_{\{v_1\}\cup L},\qquad Y'_L=X_{\{v_2\}\cup L}.
$$

Expose all other weights, including those on edges containing both centers. Then

$$
Z_n=c_0+(Y')^T B Y.
$$

Indeed each matching covers the centers either together or separately. The entry $B_{L,L'}$ vanishes for overlapping sets and otherwise is the matching sum on the complement of both centers and $L\cup L'$. Bars denote reduction to $K$.

Fix a row restriction indexed by any set $S_1$ of profile $a=b-e_d-e_t$ outside the centers. Use all rows $L=S_1\cup\{i\}$ with $i$ any available target vertex, and keep **all** columns. Denote the resulting submatrix of $\bar B$ by $D_1$. We claim

$$
\Pr(D_1\bar Y=0)=O_{b,q}\left(\frac{\log n}{\epsilon\sqrt n}\right) \tag{S3}
$$

uniformly in $S_1$. To prove it, condition on the exposed weights. For rank exceeding $10\epsilon^{-1}\log n$, pivoting again gives $n^{-5}$. For smaller rank use the mixing procedure of Section 1 on the columns of $D_1$. After discarding at most $50\epsilon^{-2}\log^2 n=o(n)$ individual columns, the remaining span has dimension $w$ and the conditional probability of zero is at most $q^{-w}+n^{-5}$.

Choose $S_2$ uniformly among sets of profile $a$ disjoint from $S_1$ and the centers. There are at least $c_b n^{r-2}$ choices. Restrict rows to $S_1\cup\{i\}$ and columns to $S_2\cup\{j\}$, with $i,j$ ranging over the common set of all target vertices outside $S_1,S_2,v_1,v_2$. Write $D_{12}$ for this square submatrix. A discarded column rules out at most $a_t+1$ choices of $S_2$. Hence for a $1-o(1)$ fraction of the choices all these columns were retained, and $\operatorname{rank}D_{12}\le w$. Consequently

$$
q^{-w}\le2\,\mathbb E_{S_2} q^{-\operatorname{rank}D_{12}}.
$$

For each fixed $S_2$ this submatrix is exactly the cofactor matrix from Section 5 of the main proof for $C_1=S_1\cup\{v_1\}$, $C_2=S_2\cup\{v_2\}$. Therefore $\mathbb E q^{-\operatorname{rank}D_{12}}\le O_b(1/n)+\gamma(n-2,1)$. Applying (S2) proves (S3).

Finally average (S3) over $S_1$. By Markov's inequality, except with probability $O_{b,q}(\log n/(\epsilon\sqrt n))$, at least half the choices give a nonzero row restriction of $\bar B\bar Y$. A single nonzero coordinate can account for at most $a_t+1$ choices. There are then $\Omega_b(n^{r-2})$ nonzero coordinates. Each gives a nontrivial character on the corresponding entry of $Y'$ by the maximal-ideal argument in the main proof. The conditional bias is bounded by $\exp(-\Omega_b(\epsilon n^{r-2}))$. Combining with the exceptional probability and summing over the fixed character group proves the theorem.

## 3. Growing rings and moduli

The field estimates in (S1)–(S3) are uniform in the field size. In fact every point bound above has absolute error $n^{-5}$, every pivot uses just $1-\epsilon/2$, and the deterministic rank gains use only $q\ge2$. All counts of sets depend only on $b$.

A row sampling refinement lets us use the full size of each star. In (S3), for any fixed $S_1$ restrict the rows further to any $d_0$ available target indices, where $2r\le d_0\le n/2$. For the resulting submatrix $D_1^*$,

$$
\Pr(D_1^*\bar Y=0)
\le C_b\left(\frac{\log n}{\epsilon\sqrt n}+\frac1{d_0}\right).
$$

Indeed the rank cutoff and column removal apply verbatim, as does the count of excluded choices of $S_2$. In the cofactor matrix $D_{12}$ keep **all columns** but only the sampled rows whose target index lies outside $S_2$. There are at least $d_0-r$ such rows. Conditional on $S_1,S_2$ and the sampled indices (all fixed independently of the weights), the expected collision probability between two uniform such rows is at most $1/(d_0-r)+\gamma(n-2,1)$. This is (2) of the main proof for two distinct rows of the symmetric cofactor matrix. The collision probability still bounds $q^{-\operatorname{rank}}$ of the rectangular submatrix from above. This proves the claimed refinement.

Let $N_*$ be the number of nonzero coordinates of $\bar B\bar Y$. Draw $S_1$ uniformly and sample $d_0$ distinct available target indices uniformly, independently of the weights. Each row is marginally uniform among all $\ge c_b n^{r-1}$ rows, by the constant number of representations. Conditional on $\bar B\bar Y$, the union bound gives probability at most $d_0 N_*/(c_b n^{r-1})$ of hitting a nonzero coordinate. Thus for $0<\lambda\le c_b/(8r)$ we may take $d_0=\lfloor\min(n/2,c_b/(2\lambda))\rfloor$. Whenever $N_*$ is less than $\lambda n^{r-1}$, the conditional probability of seeing all zeros is at least $1/2$. Averaging and absorbing $1/n$ into the existing error gives

$$
\Pr(N_*<\lambda n^{r-1})
\le C'_b\left(\frac{\log n}{\epsilon\sqrt n}+\lambda\right).
$$

Now allow the ring $R=R_n$ to vary. Suppose that all edge laws **projected to each residue field** have nontrivial character biases at most $1-\epsilon$ with $\epsilon\sqrt n/\log n\to\infty$. Suppose the original laws on $R$ have nontrivial biases at most $\rho_R\le1$, possibly much closer to one. Write $h_R$ for the number of maximal ideals. Then

$$
d_{\rm TV}(\mathcal L(Z_n),\operatorname{Unif}(R))
\le C'_b h_R\left(\frac{\log n}{\epsilon\sqrt n}+\lambda\right)
  + |R|\rho_R^{\lambda n^{r-1}}. \tag{S4}
$$

To see this, condition on everything except $Y'$, using the same two centers for all residue fields. Except on a set of probability at most the first term, the vector $BY$ has at least $\lambda n^{r-1}$ coordinates nonzero modulo each maximal ideal, simultaneously. The sets of coordinates may differ. On this good event *each* nontrivial character of $R$ therefore has conditional bias at most $\rho_R^{\lambda n^{r-1}}$, by choosing a maximal ideal containing its multiplicative annihilator. Fourier inversion gives the second term for conditional total variation, and averaging gives (S4). This order of conditioning ensures that the exceptional probability is paid only once.

**Uniform finite fields.** In particular, uniform independent inputs on any finite field, of arbitrary size and characteristic, give total variation $O_b(\log n/\sqrt n)$ for $r\ge3$, uniformly over the field. For any profile with a repeated part, the bound improves to $O_b(\log n/n)$ in this model. Indeed, (3) then has conditional probability $q^{-s}$ exactly, and the proper subspace from Section 3 of the main proof gives $P\le D/2$ on $G\ne0$. Use $\alpha=1/2$ in (S1), $T=\lceil12\log n\rceil$, and $\eta=1/2$. This gives $O_b(\log n/n)$ in (S2). For (S3) no columns need be discarded, since the sum is uniform on the full span, and the improved bound follows.

**Growing prime powers.** For independent Bernoulli edge probabilities in $[p_0,1-p_0]$ with $p_0>0$ fixed, take any fixed finite set of primes and allow $M=M_n\ge2$ to have arbitrary prime factors from that set. Then the number of perfect matchings is asymptotically uniform modulo $M$ whenever

$$
M=o(n^{(r-1)/2}).
$$

For example, the number of perfect matchings of a random 3-uniform hypergraph is asymptotically uniform modulo any power of two that is $o(n)$.

To prove this, all residue fields of $R=\mathbb Z/M\mathbb Z$ have fixed bounded sizes, so $h_R$ and $1/\epsilon$ are bounded. Set $\lambda=M/n^{(r-1)/2}=o(1)$. As in (S4), with probability $1-o(1)$, for each prime $p\mid M$ at least $\lambda n^{r-1}$ entries of $BY$ are units modulo $p$. On that event choose disjoint lists of such entries, one list per prime, each of length $L=\lfloor\lambda n^{r-1}/h_R\rfloor$. This is possible greedily and $L/M^2\to\infty$. Write the chosen entries as $z_{p,j}$, $1\le j\le L$.

Let $\|x\|$ denote distance to the nearest integer. By the Bernoulli character identity, the conditional bias at frequency $a$ is at most
$\prod_{j=1}^L f_j(a)$, where

$$
f_j(a)=\prod_{p\mid M}\exp\big(-c_{p_0}\|a z_{p,j}/M\|^2\big).
$$

For each $j$ the map $a\mapsto(a z_{p,j}\bmod M)_{p\mid M}$ is injective, since its kernel is divisible by the full power of every $p$ in $M$. Consequently

$$
\sum_{a\ne0} f_j(a)^L
\le\left(1+2\sum_{u\ge1}\exp(-c_{p_0}Lu^2/M^2)\right)^{h_R}-1=o(1)
$$

uniformly in $j$, the frequencies ranging over $\mathbb Z/M\mathbb Z$. Hölder's inequality with all exponents $L$ gives $\sum_{a\ne0}\prod_j f_j(a)=o(1)$. Conditional Fourier inversion and averaging prove the assertion.

For unrestricted prime factors the simpler estimate (S4) gives uniformity whenever $M^2\log M\log n=o(\sqrt n)$. Indeed $\rho_R\le\exp(-c_{p_0}/M^2)$ and $\epsilon\ge c'_{p_0}/M^2$ by the Bernoulli character identity, $h_R\le\log_2 M$, and we can take $\lambda=\sqrt{M^2\log M/n^{r-1}}$.
