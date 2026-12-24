# Exact polynomial-time sampling of sign matrices through the cube-root rank regime

**Theorem.** For an absolute \(c_0>0\) there is one exact uniform fair-bit sampler for real-rank-\(r\) sign matrices of order \(n\) with expected running time polynomial in \(n\) throughout \(r^3\log(r+1)\le c_0 n\); in particular this holds for \(r^3\log(r+1)=o(n)\). In that latter regime, uniformly for \(r\ge3\),
\[
\#\{A\in\{\pm1\}^{n\times n}:\operatorname{rank}A=r\}
 \sim \frac{2^{1-r}}{r!}\left(r\,2^{r+1}\right)^n .
\]
With probability \(1-o(1)\), a uniform such matrix has exactly \(r\) row types up to sign or exactly \(r\) column types up to sign.

This is a stronger quantitative partial answer to [Nati Linial's 2007 Problem 9](https://ems.press/content/serial-article-files/46090#page=73), not an efficient algorithm for all ranks up to \(n-1\). It uses the lattice/face counting and exact conditional sampling from the companion note, and [Kupavskii–Tsarev, Theorem 3, *Stability for binary scalar products*](https://doi.org/10.1016/j.ejc.2026.104376) for the structural gap (2024 preprint, 2026 journal). The sampler is exact, not an approximation by the overwhelmingly typical model. Targeted searches for fixed or growing rank counts and for an exact Linial sampler in this regime found no matching theorem; almost-full-rank singularity estimates are a different regime. The binary scalar product extremal and stability results are credited, not reproved.

## 1. Typical matrices and an explicit exceptional envelope

A projective row/column type here means equality up to multiplication by \(-1\). Any sign matrix of rank \(r\) has at least \(r\) types on each side. Let \(\mathcal G_R,\mathcal G_C\) be the matrices of rank \(r\) with exactly \(r\) types on the indicated side, and call their complement within rank \(r\) the exceptional family \(\mathcal X\). Put \(d=r-1\).

Normalize signs by making the first row and column all \(+1\), and convert signs to bits entrywise \(v\mapsto(1-v)/2\). This produces an \(n\times n\) binary matrix of rank \(d\) with zero first row and column (or its \((n-1)\times(n-1)\) interior). Each binary result has exactly \(2^{2n-1}\) sign lifts, as in the companion note. Distinct rows and columns of the zero-padded binary matrix are exactly the projective types of the sign matrix: after signing, the first column makes all row signs canonical, and the first row makes all column signs canonical; the additional signing on the other index is an invertible coordinatewise sign change. Thus exceptional matrices have at least \(r+1=d+2\) types on both sides in the binary model.

Delete duplicate rows and columns in the zero-padded matrix, then extend its rank-\(d\) factor sets to a maximal compatible pair. This can be done without decreasing either cardinality: for an initial spanning pair \((A,B)\), first set \(B'=A^\diamond\supseteq B\), then \(A'=(B')^\diamond\supseteq A\); compatibility gives \((A')^\diamond=B'\). Both sides span, and have size at most \(2^d\) when measured on a basis of the opposite side. The resulting distinct-row/column binary matrix is one of the maximal templates from the companion. If its sizes are \(p,q\), [Kupavskii–Tsarev Theorem 3, exact statement](https://arxiv.org/pdf/2404.17933#page=2) gives \(pq\le d2^d+2d\) when \(p,q\ge d+2\). For \(r=3\) this is \(pq\le12<16\), so \(\mathcal X\) is empty; the case \(r=2\) is also empty by \(\max(p,q)\le2^d\). For \(r\ge4\),
\[
d2^d+2d = r2^{r-1}\left[1-\frac{1-(r-1)2^{2-r}}r\right]
\le r2^{r-1}\left(1-\frac1{4r}\right),
\]
since \((r-1)2^{2-r}\le3/4\).

Here is a computable envelope, not just an asymptotic estimate. Put
\[
D=d(d+1)/2,\quad L=d+d\lceil\log_2(d+1)\rceil,\quad
M_d=(D+1)^D\sum_{i=0}^{L}2^{di}.
\]
The companion §1 shows directly that the number of lattices is at most the sum in this expression, by lists of at most \(L\) binary generators; for each lattice there are at most \((D+1)^D\) possible faces. The companion §4 thus bounds the template count by \(M_d\). Any fixed \(p\times q\) template yields at most \(p^n q^n\) binary matrices by assigning each labelled row a template row and each labelled column a template column. No restriction to first-row or first-column zero is needed for this upper bound. Set the integer
\[
U_X=2^{2n-1}M_d(d2^d+2d)^n\quad (r\ge4),\qquad U_X=0\quad (r\le3).
\tag{1}
\]
This is always an upper bound on \(|\mathcal X|\), computable in polynomial time in \(n+r\); its bit length is \(O(rn+r^2\log(r+1))\).

## 2. Exact good-family envelope and sharp asymptotics

Write \(S(n,r)\) for the second-kind Stirling number and \(Q_{r,n}\) for the number of \(r\times n\) sign matrices of row rank \(r\). A matrix of \(\mathcal G_R\) is uniquely a partition of the labelled rows into \(r\) blocks, an independent sign row for the least-index representative in each block (blocks ordered by those indices), and one relative sign for each nonrepresentative. Rank \(r\) of the representative matrix implies it has no duplicate projective rows. Thus
\[
|\mathcal G_R|=|\mathcal G_C|=S(n,r)2^{n-r}Q_{r,n}.
\tag{2}
\]
The representative rows can be generated from an unconditional fair \(r\times n\) sign array, rejecting if rank fails. That failure has probability at most \(2^{O(r^2)-n}\): if the \(n\) independent column samples in \(\{\pm1\}^r\) span a proper subspace then their span has a basis of \(<r\) such points, giving at most \(\sum_{j<r}2^{rj}\) possible spans, and each proper subspace contains at most \(2^{r-1}\) cube vectors (project injectively onto at most \(r-1\) coordinates). Also \(S(n,r)=(r^n/r!)(1+O(r e^{-n/r}))\) by the usual onto-map count and union bound over empty labels.

For \(r\ge3\), the unconditional representative matrix has at most \(r\) projective column types with probability at most
\[
\binom{2^{r-1}}r\left(\frac r{2^{r-1}}\right)^n
\le 2^{O(r^2)}(3/4)^n .
\]
Choosing row-block copies and relative signs embeds its column space injectively and preserves the number of projective column types. Thus \(|\mathcal G_R\cap\mathcal G_C|=o(|\mathcal G_R|)\) uniformly in the stated regimes. Put
\[
U_G=2S(n,r)2^{n-r+rn},
\tag{3}
\]
the exact size of the unconditional encoding space (row or column orientation). By (1), the stability gap, and the Stirling estimate, for \(r\ge4\) with \(n\gg r\log(r+1)\),
\[
U_X/U_G\le \exp(C_1r^2\log(r+1)-n/(4r))
\tag{4}
\]
for an absolute \(C_1\). Equations (2)–(4) give the stated asymptotic count and typicality. The exact small-rank formulas are \(2^{2n-1}\) for rank 1 and \(2^{2n-1}(2^{n-1}-1)^2\) for rank 2, by the sign normalization and binary ranks 0 and 1.

## 3. Exact rejection sampler, including the rare branch

The companion's FPT algorithm also counts and uniformly samples \(\mathcal X\) in \(2^{O(r^2\log(r+1))}\operatorname{poly}(n)\) expected bit operations. To see this, modify the binary row-word DP by tracking the distinct row-coordinate vectors seen so far, until their count is \(>r\), then replacing the set by an absorbing mark. Start the tracker with \(0\) for the forced binary first row. At a terminal full-rank row state, the row-coordinate vectors distinguish the actual rows, so retain only the absorbing states. On the column DP likewise track the actual distinct coefficient vectors, start with \(0\) for the forced first column, and require the absorbing mark at the end. The companion's terminal compatible set has size at most \(2^d\); either truncated tracker therefore adds a factor at most \(1+\sum_{i\le r}\binom{2^d}i=2^{O(r^2)}\) to the number of states, with the convention that impossible subset sizes contribute zero. If a column transition holds its greedy pivot phase fixed, count each chosen vector separately so the tracker updates correctly. These two imposed marks exactly enforce \(\mathcal X\); choose the first row and column signs independently at the end. If the count \(N_X=|\mathcal X|\) is zero there is nothing to sample.

Perform independent trials as follows.

* With probability \(U_G/(U_G+U_X)\), pick a uniform encoding from (3): orientation by a fair bit, partition uniformly, relative signs and the representative matrix independently fair. A uniform partition can be obtained by a uniform onto map \([n]\to[r]\) and forgetting its labels (exact suffix counts, or rejection of non-onto maps). Reject rank failure. Otherwise output the encoded matrix unless it lies in both \(\mathcal G_R\) and \(\mathcal G_C\), in which case retain it with probability \(1/2\). Each matrix in \(\mathcal G_R\cup\mathcal G_C\) has conditional probability exactly \(1/U_G\) of being emitted on this branch: one encoding outside the intersection, two with half acceptance in it.
* With probability \(U_X/(U_G+U_X)\), run the exceptional DP to obtain \(N_X\). With probability \(N_X/U_X\), emit a uniformly sampled exceptional matrix via its suffix counts; otherwise reject. A zero-weight branch is skipped. Each exceptional matrix has conditional probability exactly \(1/U_X\).

Each rank-\(r\) matrix therefore has probability \(1/(U_G+U_X)\) of being emitted on any single trial. Repeat until emission, which gives exactly the uniform law. All ratios are of explicitly computable integers and can be implemented with the usual exact integer rejection using fair bits. For \(r=1,2\) one can instead use the direct binary factorizations and independent signs above.

For \(r\ge3\), the first branch accepts with probability \(1-o(1)\) under \(r^3\log(r+1)\le c_0 n\) for sufficiently small fixed \(c_0\), by the rank and overlap bounds. Its cost is polynomial. By (4), the expected cost contribution per trial of the rare branch is at most
\[
\operatorname{poly}(n)\,\exp(C_2 r^2\log(r+1)-n/(4r))
\]
for an absolute \(C_2\), absorbing the complete conditional DP cost. This is polynomial uniformly when \(c_0\) is chosen small enough, and even exponentially suppressed in \(n/r\) in the little-\(o\) regime. Total success probability tends to one, so the expected number of trials stays bounded. All exceptional-branch samples are nevertheless handled exactly. This proves the exact expected-polynomial bound; no deterministic worst-case polynomial bound in this growing-rank regime is asserted.