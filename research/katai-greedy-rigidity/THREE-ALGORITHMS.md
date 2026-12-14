# Szabó's triadditivity problem for ratio limits below one and power gaps

Research draft. Proposed proof, pending independent review.

## 1. Problem and result

Here $L_n$ **includes** $\lambda_n$. Let $\lambda_1>\lambda_2>\cdots>0$ be summable and satisfy
$$
 L_n=\sum_{i\ge n}\lambda_i,\qquad \lambda_n\le L_{n+1}.
$$
These are binary interval-filling sequences. For $x\in[0,L_1]$ and the remainder $r$ before digit $n$, use the three rules for choosing a one:

* regular (greedy): $r\ge\lambda_n$;
* quasiregular: $r>\lambda_n$;
* antiregular (lazy): $r>L_{n+1}$.

Otherwise choose zero. In the first two cases subtracting the chosen amount leaves a remainder in $[0,L_{n+1}]$. The third rule is the digitwise complement of the greedy rule at $L_1-x$. Call $G:[0,L_1]\to\mathbb R$ triadditive when for each of these three expansions, with digits $\delta_i(x)$,
$$
 G(x)=\sum_{i\ge1}\delta_i(x) a_i,\qquad a_i=G(\lambda_i),
$$
with ordinary convergence at every point.

[T. Z. Szabó, 1993 dissertation, Chapter I and §6.3, Theorem 6.3.2](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1487844105976394&disposition=inline), raises the general linearity question and proves it when $\lambda_n\ge\lambda_{n+1}+\lambda_{n+2}$ for every $n$. See also his 1992 *Triadditive functions*, Ann. Univ. Sci. Budapest., Sect. Comput. 13, 25–33, as cited in [Farkas (2002), Theorem 2.8 and reference 8](https://publi.math.unideb.hu/load_doc.php?p=769&t=pap#page=3). For geometric weights this condition gives the range up to $(\sqrt5-1)/2$. Farkas's two **specially chosen** algorithms for arbitrary sequences are a different hypothesis.

**Theorem.** Every triadditive $G$ is linear in each of these cases:

1. $\lambda_{n+1}/\lambda_n$ tends to a limit $\theta<1$. In particular this covers **all** geometric interval-filling sequences.
2. $\lambda_{n+1}/\lambda_n\to1$ and the following scale conditions hold. Put
$$
 k(j)=\max\{k:L_k\ge\lambda_j\},\qquad \ell_j=\lambda_{k(j)},\qquad
 \Delta_j=\lambda_{j-1}-\lambda_j\quad(j\ge2).
$$
Assume $\ell_{j+1}/\ell_j\to1$ and $\Delta_j\ge4\ell_j$ eventually. In particular this covers $\Delta_j\sim cp\,j^{-p-1}$ with $p>1,\ c>0$.

No general arbitrary-sequence conclusion is asserted.

## 2. From three expansions to reflected prefixes

First $G$ is continuous. This is the regular-plus-quasiregular continuity principle, cf. [Farkas, Theorem 2.4](https://publi.math.unideb.hu/load_doc.php?p=769&t=pap#page=3) and [Daróczy–Kátai (1988), Theorem 7.1](https://acta.bibl.u-szeged.hu/15194/1/math_052_fasc_003_004_337-347.pdf#page=10). Since Definition 1.3 in the latter uses absolute summability we include the convergence detail.

The series $\sum_i a_i$ converges by the all-one expansion at $L_1$. The greedy series are uniformly Cauchy. Otherwise one can extract arbitrarily late finite segments of greedy strings with coefficient sum of modulus at least a fixed $\epsilon>0$. Discard through the first zero of each such segment: the initial run of ones contributes less than $\epsilon/2$ sufficiently far out by convergence at $L_1$, so there must be such a zero. Each remaining block, padded with zeros everywhere else, is greedy for its value. Indeed its sum is strictly below the weight at that discarded zero, and every zero inside the block has a suffix of sum strictly below its own weight. Concatenate infinitely many such blocks at their original positions with zeros in the gaps, choosing each next start so far out that the entire weight tail there is smaller than every positive slack at zeros through the end of the preceding finite concatenation. Zeros in each new gap up to the discarded zero have at least that zero's weight, and the new block fits strictly below it. Thus in the infinite word every zero still has suffix strictly below its weight, so this is a greedy word. Its series is not Cauchy, a contradiction.

Every finite prefix of a quasiregular expansion is greedy for its own prefix sum, since each nonsaturated zero has suffix at most its weight and truncation discards a positive remainder for a positive input. Thus the same uniform Cauchy bound holds for quasiregular strings. At each fixed depth the greedy prefix is locally constant from the right and agrees on a sufficiently small left neighborhood with the quasiregular prefix at the reference point, by the finite threshold comparisons. Uniform convergence and the two representations of $G$ give continuity, including the one-sided endpoint statements.

Complements now give
$$
 G(L_1-x)=G(L_1)-G(x).
$$
Write $A_n=\sum_{i\ge n}a_i$. By taking the first $n-1$ digits all one and using the complement identity,
$$
 G(L_n-u)=A_n-G(u),\qquad 0\le u\le\min(\lambda_{n-1},L_n),\quad n\ge2,
 \tag{1}
$$
since the remaining amount $u<\lambda_{n-1}$ is expanded just as from the origin; use continuity at equality. Also
$$
 G(\lambda_j+u)=a_j+G(u),\qquad 0\le u\le\min(\lambda_j,\Delta_j)
 \quad(j\ge2).
 \tag{2}
$$
Indeed $\lambda_j+u<\lambda_{j-1}$ and $u<\lambda_j$ suffice, and endpoints follow by continuity.

We call $t$ a reflection of reach $b$ if $0<b\le t$ and
$$
 G(t-u)=G(t)-G(u),\quad 0\le u\le b.
$$
In particular, if $t=L_i-\lambda_j>0$, (1)–(2) give a reflection of reach

* $\min(t,\lambda_j,\Delta_j)$ if $t\le\lambda_{i-1}$;
* $\min(t,\lambda_{i-1})$ if $t\le\min(\lambda_j,\Delta_j)$.

For the first compare $G(L_i-(t-u))=G(\lambda_j+u)$, and for the second compare $G(L_i-u)=G(\lambda_j+t-u)$. In both, the constant is fixed by $u=0$.

A period $p>0$ of reach $r>0$ means $G(p+u)=G(p)+G(u)$ for $0\le u\le r$. Two reflections $t>t'$ of reaches $b,b'$ give a period
$$
 p=t-t',\qquad r=\min(b-p,b')
 \tag{3}
$$
whenever the displayed reach is positive: compare the two formulas at $t'-u$.

If periods $p,q$ have reaches at least $q,p$ respectively, their slopes $G(p)/p,G(q)/q$ are equal. Indeed integrate the first difference over $[0,q]$ and the second over $[0,p]$; the two left sides are identical by cancellation. Consequently, if there are periods $p_n\to0$ of reaches $r_n$ such that consecutive periods fit within each other's reaches, all have one slope $c$ and $G$ is linear near zero. To see the last point, $H(x)=G(x)-cx$ has ordinary periods $p_n$ on $[0,p_n+r_n]$. Beginning in the first such interval, reduce the argument modulo its period, then modulo the next, and so on. Each reduced argument is below the preceding period, hence permitted for the next reduction. The values of $H$ are unchanged and the arguments tend to zero.

Linearity near zero always suffices: $G(\lambda_j)=c\lambda_j$ then holds for all large $j$, and the quasiregular expansion of $\lambda_i$ uses only later digits. Backward induction and greedy additivity finish.

## 3. Ratio limit below one

Here $L_j/\lambda_j\to1/(1-\theta)$ by geometric domination, and interval filling requires $\theta\ge1/2$.

For $\theta<2/3$, eventually $2\lambda_{n-1}\ge L_n$. Hence (1) holds on the whole $[0,L_n]$ by interchanging $u$ and $L_n-u$. Two consecutive full reflections give $G(\lambda_n+u)=a_n+G(u)$ for every $0\le u\le L_{n+1}$. For a sufficiently late tail starting at $N$, this implies complete additivity on $[0,L_N]$: apply the translations to any finite subsum, then take limits by continuity. All subseries converge, hence the coefficients on this tail are absolutely summable. The complete-additivity theorem of Daróczy–Kátai–Szabó, *Arch. Math.* 54 (1990), 173–179, as stated in [Farkas, Theorem 2.1](https://publi.math.unideb.hu/load_doc.php?p=769&t=pap#page=3), now gives linearity there.

For $2/3\le\theta<1$, choose the integer $s\ge0$ with
$$
 1<\frac{\theta^s}{1-\theta}\le\frac1\theta .
$$
Put $t_j=L_{j+s}-\lambda_j$. Then
$$
 \frac{t_j}{\lambda_j}\longrightarrow
 a:=\frac{\theta^s}{1-\theta}-1\in(0,(1-\theta)/\theta].
$$
In particular $t_j\le\lambda_{j+s-1}$ eventually, since
$a\le\theta^s<\theta^{s-1}$ by $\theta^{s+1}\le1-\theta$. Also
$\Delta_j/\lambda_j\to(1-\theta)/\theta$. The first reflection rule gives a reach
$b_j=\min(t_j,\lambda_j,\Delta_j)\sim t_j$. This includes the limiting equality case; no exact upper bound $t_j\le\Delta_j$ is needed.

Now $t_{j+1}/t_j\to\theta$ so $p_j=t_j-t_{j+1}>0$ eventually. By (3) its reach satisfies $r_j\sim t_{j+1}$. Hence $p_j/r_{j+1}\to(1-\theta)/\theta^2<1$ and $p_{j+1}/r_j\to1-\theta<1$. The period argument proves the first assertion.

## 4. Ratio one with separated scales

Put $k=k(j)$. Since $0\le L_k-\lambda_j<\lambda_k=\ell_j$, the two centers
$$
 u_j=L_{k-1}-\lambda_j,\qquad v_j=L_{k-2}-\lambda_j
$$
belong to $[\ell_j,4\ell_j]$ for large $j$, by the ratio limit. Also $\Delta_j=o(\lambda_j)$, so each is at most $\min(\Delta_j,\lambda_j)$. The second reflection rule proves both have reach at least $\ell_j$.

At any sufficiently small scale $z>0$, take many indices with $\ell_j\in[z,2z]$ and distinct $k(j)$. The number of distinct values in this band tends to infinity since $\ell_j$ is nonincreasing to zero with consecutive ratios tending to one. The pairs $(u_j,v_j)$ are distinct because $v_j-u_j=\lambda_{k(j)-2}$, and lie in $[z,8z]^2$. By fixed-grid pigeonholing there are two pairs with both coordinate differences smaller than $z/10$, one difference nonzero. Applying (3) in this coordinate gives a period in $(0,z/10)$ with reach $\ge9z/10$. Taking successive dyadic $z$ gives the required chain.

For the stated example, summation gives $\lambda_j\sim cj^{-p}$ and $L_k\sim c k^{1-p}/(p-1)$. Thus $k(j)\sim(j^p/(p-1))^{1/(p-1)}$, $\ell_j$ is asymptotic to a positive constant times $j^{-p^2/(p-1)}$, and $\Delta_j/\ell_j\to\infty$. This proves the second assertion.
