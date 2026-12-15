# Unbounded covering multiplicity for fixed Latin squares at and beyond the square scale

The improvement concerns unrestricted column sets above the square scale in arbitrary fixed Latin squares. The prime square-root budget result is prior work; see §8. The [exact finite diagnostic](check-internal-split.py) checks identities used in the proof, not the asymptotic theorem.

## 1. The theorem and strategy

Let $L:\mathcal I\times\mathcal C\to\mathcal Y$ be a Latin square of order $n$: each row and each column lists every symbol once. Given a row set $S$ of size $k$, set
\[
 \kappa_L(S)=\frac{k}{n}\min\{|T|:T\subseteq\mathcal C,\ L(S,T)=\mathcal Y\}.
\]
Its reciprocal is the covering efficiency. We take $S$ uniformly among the $k$-subsets of the rows; $T$ may be chosen after seeing $S$. All logarithms are natural.

**Theorem.** For every fixed real $K\ge1$ there exists a constant $\delta(K)>0$ such that, uniformly over integers $n$ and deterministic Latin squares $L$ satisfying
\[
                 k^2/\log k\ \le n\le\ k^{2+\delta(K)},
\]
the probability that $\kappa_L(S)\le K$ tends to zero as $k\to\infty$. In fact for each fixed $K$ the supremum probability in this range is $O_{K,A}(k^{-A})$ for every fixed $A>0$.

In particular $\kappa_L(S)\to\infty$ in probability whenever $n\ge k^2/\log k$ and $n\le k^{2+o(1)}$. This applies to any fixed finite-group multiplication table, with no commutativity or cyclic-order assumption, and to the cyclic translates in [Bollobás–Janson–Riordan, Question 7.4](https://arxiv.org/pdf/0910.3815#page=21). For each fixed $K$, it also rules out cost $K$ for each fixed power $k=\lfloor n^\theta\rfloor$ sufficiently close to $1/2$ from below. The theorem does **not** give one fixed power above the square for which divergence is proved, an effective optimized $\delta(K)$, or the full efficiency threshold. Nor is it simultaneous over Latin squares chosen after the rows are revealed.

Put $m=n/k$. For a row list $A$ and a column set $T$ let
\[
  f_{A,T}(y)=\#\{(s,x)\in A\times T:L(s,x)=y\},\qquad
  M_A(y,x)=f_{A,\{x\}}(y).
\]
Lists count positions with multiplicity. For fixed $y$, the witnesses in $A\times T$ use distinct positions, and if $A$ consists of distinct rows they also use distinct columns. Let $\mathbb E_y$ denote averaging over a uniform symbol. We use the falling factorial $(t)_j=t(t-1)\cdots(t-j+1)$, with $(t)_0=1$. A failure probability smaller than every fixed inverse power is called negligible: for fixed parameters its probability is $O_A(k^{-A})$ for every $A>0$.

Here is the main argument. It will be implemented at a sequence of **finite** levels of precision, with the power above two fixed at each level. Suppose $T$ is a cover with $|T|\le K m$.

1. An independent held-out portion of the rows has approximately Poisson factorial moments up to any prescribed fixed order, **uniformly over all subsets** of a sufficiently small column dictionary. To prove this, a separate internal split tests column thinnings that are sparse in every dictionary row; averaging the split and thinning gives an exact damped factorial recurrence. After truncation the moments hold simultaneously over all sufficiently short dictionary descriptions.
2. Split $T=Q\sqcup V$. On $Q$, each column is either described by a few seeds or detectable if any of many influential rows is not held out. On $V$, look at an incidence in a column $x$ and remove $x$ and **that column's own** bounded set of influential rows. For almost all columns, polynomial tests of this reduced occupancy agree on average with the full symbol-law tests. Otherwise a shorter description captures more columns. This uses different seed scales and a finite saturation argument.
3. The held-out comparisons imply that $Q$ leaves a positive fraction of symbols empty. In a subsequential limit let $X,Y$ be the respective occupancies of $Q,V$ at a uniform symbol. The reduced incidence measure for $V$ must be $v$ times their joint law, $v=\lim |V|/m$. But at the least $j$ with positive mass at $X=0,Y=j$, coverage forces $j>0$, and each of the $j$ incidences reduces the second count by at least one without increasing the first. This contradiction requires neither independence of the two counts nor an assumption that all deletions are the same.

For estimates we initially sample the $k$ rows independently with replacement. When $n\ge k^2/\log k$ the probability of distinctness is at least $\exp(-k^2/n)\ge k^{-1}$ for large $k$, by $\log(1-u)\ge-2u$ for $0\le u\le1/2$. Thus negligible failure probabilities stay negligible on conditioning. Conditional on distinctness and forgetting order this gives the required model.

## 2. Matrix sign estimate

We recall the standard one-family noncommutative Khintchine bound; compare [Bandeira, Lucca, Nizić-Nikolac and van Handel, *Matrix Chaos Inequalities and Chaos of Combinatorial Type*, Theorem 2.4](https://web.math.princeton.edu/~rvan/chaosconf241224.pdf#page=5). Suppose $A_i$ are deterministic real rectangular matrices whose dimensions and index ranges are bounded by fixed powers of $k$. For independent fair signs $\varepsilon_i$,
\[
 \mathbb E\left\|\sum_i\varepsilon_i A_i\right\|
 \ll \sqrt{\log k}\max\left\{
 \left\|\sum_i A_i A_i^{\mathsf T}\right\|^{1/2},
 \left\|\sum_i A_i^{\mathsf T} A_i\right\|^{1/2}\right\}.
\tag{1}
\]
Here $\|\cdot\|$ is Euclidean operator norm; the constant allows the fixed dimension exponents.

For completeness, dilate $A_i$ to the symmetric matrix $H_i$ with zero diagonal blocks and off-diagonal blocks $A_i,A_i^{\mathsf T}$. The sign norm in expectation is at most $\sqrt{\pi/2}$ times the corresponding Gaussian expectation by conditioning independent standard normals on their signs and using Jensen. Put $X=\sum g_i H_i$ for these normals. Gaussian integration by parts gives, for an integer $p\ge1$,
\[
 \mathbb E\operatorname{tr} X^{2p}
  =\sum_i\sum_{a=0}^{2p-2}
     \mathbb E\operatorname{tr} H_i X^a H_i X^{2p-2-a}
  \le (2p-1)\left\|\sum_i H_i^2\right\|\mathbb E\operatorname{tr} X^{2p-2}.
\]
In an eigenbasis of $X$, each mixed trace is at most $\operatorname{tr}H_i^2 X^{2p-2}$ by taking absolute eigenvalues, weighted AM–GM and symmetry of the squared entries of $H_i$ (the $p=1$ case is direct). Iteration and $p=\lceil\log(2N)\rceil$ for dilation dimension $N$ give the one-family bound since $\|\sum H_i^2\|^{1/2}$ is the larger of the two concatenation norms.

For any fixed number $b\le k$ of independent uniform rows and their list $B$, outside a negligible event,
\[
                 \|M_B-b\mathbf J/n\|\le C\sqrt k\log k,           \tag{2}
\]
where $\mathbf J$ is the all-ones matrix. Indeed symmetrization with independent copies and random pair exchanges gives an expected norm at most twice the expected signed norm of a sum of the row permutation matrices. Their two concatenation norms are $\sqrt b$, so (1) gives $O(\sqrt{k\log k})$ in expectation. Replacing a row changes the norm by at most two, and bounded differences proves (2). Throughout, $n$ is bounded by a fixed power of $k$.

For a uniform distinct row set $S$ of size $k$, outside a negligible event,
\[
 d(x,u)=|L(S,\{x\})\cap L(S,\{u\})|
                       \le (\log k)^2\qquad(x\ne u).              \tag{3}
\]
For each column pair the equal-symbol correspondence on rows is a fixed-point-free permutation. Its directed cycles decompose into at most three matchings of arcs with disjoint endpoints within a matching, including two-cycles. For a given matching, the probability of at least $a$ arcs internal to $S$ is at most $\binom na(k/n)^{2a}\le(e k^2/(na))^a$. Take $a=\lceil(\log k)^2/3\rceil$ and union bound over the pairs. We used $k^2/n\le\log k$.

## 3. Fixed dictionaries: arbitrarily many factorial moments

Fix an integer $D\ge3$. For definiteness take
\[
 \mu=\frac{1}{10^5 (D+2)^2 2^{D+2}},\qquad
        k^2/\log k\le n\le k^{2+\delta},\quad 0<\delta\le\mu .
\]
For a list $A$ of $a\le k$ independent uniform rows and a fixed dictionary $\mathcal D\subseteq\mathcal C$ of size at most $m k^\mu$ independent of $A$, uniformly over all these choices,
\[
 \mathbb E_A\sup_{\substack{H\subseteq\mathcal D\\ t=|H|\le K m}}
 \left|\mathbb E_y(f_{A,H}(y))_j-(at/n)^j\right|=o(1)
                                      \qquad(1\le j\le D+1).       \tag{4}
\]
The proof uses an **internal** random row split for this fixed-dictionary lemma only. It is separate from the split in §§4–6 used to discover dictionaries. An internal column thinning produces a low-entropy family of symbol sets which intersect each row of the dictionary sparsely. This last feature is essential for the concentration exponent.

### 3.1. Testing against sparse symbol sets

Enlarge the fixed dictionary deterministically to size $M=\lfloor m k^\mu\rfloor$, which only increases the supremum. Put
\[
 \Lambda=k^{2\mu},\qquad \zeta=\frac1{100(D+2)},\qquad
             \beta=\zeta/10,\qquad u=k^{-\zeta}.
\]
For a random list $A$ the following hold outside a negligible event:
- $f_{A,\mathcal D}(y)\le\Lambda$ at every symbol $y$.
- For every column $x$ and every row value $s$, at most $\Lambda$ positions $v$ in $A$ satisfy $L(v,x)\in L(s,\mathcal D)$, writing $v$ also for its row value.

Each test accepts exactly $M$ row values by the Latin property, with mean count at most $k^\mu$. Use binomial upper tails and a polynomial union bound. These conditions persist on sublists, and also hold with negligible failure for a uniform distinct list by conditioning.

Independently split the positions of $A$ by fair coins into $B'$ and $R'$. For $1\le\ell\le D$ and any seed $U\subseteq\mathcal D$ of size at most $4K m u$, put
\[
              W=\{y:f_{B',U}(y)=\ell\}.
\]
Keep only symbol sets satisfying the condition
\[
           |W\cap L(s,\mathcal D)|\le 2M(2u\Lambda)^\ell
                                \quad\text{for every row value }s.             \tag{5}
\]
This condition depends only on the Latin square, $B'$, $\mathcal D$ and $U$. Without conditioning on either of the two initial list bounds, conditional only on the split positions and $B'$ in the independent model, $R'$ still consists of independent uniform rows. For any fixed retained $W$, consider
\[
 T(W)=\sup_{\substack{H\subseteq\mathcal D\\t=|H|\le Km}}
 \left|\frac{2}{n}\sum_{s\in R'} |L(s,H)\cap W|
          -\frac{2|R'|t}{n}\frac{|W|}{n}\right|.
\]
The expected supremum is bounded by $(2/n)M\sqrt k$: sum over all $x\in\mathcal D$ the expected absolute centered column counts of symbols in $W$, each bounded by $\sqrt k$. By (5), changing one held-out row changes $T(W)$ by at most $4M(2u\Lambda)^\ell/n$. The expectation bound is $O(k^{-1/2+\mu})=o(u^\ell k^{-\beta})$, and bounded differences shows that
\[
                    T(W)\le u^\ell k^{-\beta}                    \tag{6}
\]
except with probability at most
\[
             \exp(-\Omega_{K,D}(k^{1-2\beta-2\mu-4\mu\ell})).
\]
The log-count of possible seeds is $O_{K,D}(1+m u\log k)$, and $1-2\beta-2\mu-4\mu D>1+\delta-\zeta$. Thus (6) holds simultaneously for **all** retained seeds and degrees outside a negligible event. We can now condition on distinctness of $A$, costing at most a factor $k$ in failure probability. For a uniform distinct $A$, except with negligible probability, the two initial list conditions hold and the conditional probability of failure of this simultaneous event over the split is at most $k^{-10D}$, by Markov's inequality.

### 3.2. Seed thinning gives the factorial recurrence

Fix any such good distinct $A$, then fix **any** $H\subseteq\mathcal D$ of size $t\le K m$. In addition to the random split, sample $U$ independently inside $H$ with Bernoulli probability $2u$ per column. The upper seed-size bound fails with negligible probability by binomial tails (dominate by $\lceil K m\rceil$ trials). For every split, conditional on $A,H,B'$, each symbol has at most $\Lambda$ possible witnesses through $B'\times H$, on distinct columns. Consequently the probability over $U$ that $y\in W$ is at most $(2u\Lambda)^\ell$. For each fixed row value $s$, the seed expectation of $|W\cap L(s,\mathcal D)|$ is at most $M(2u\Lambda)^\ell$. Altering one seed column changes this count by at most $\Lambda$, by the second list condition of §3.1. Therefore (5) fails with negligible probability over the seed by bounded differences and a union over $s$: the exponent is at least a constant times
\[
             \frac{M^2(2u\Lambda)^{2\ell}}{K m\Lambda^2},
\]
which grows by a positive power of $k$ since $m\ge k/\log k$ and $\zeta D<1/100$. The case of an empty $H$ needs no estimate. Notice that this thinning argument is for a given $H$ on an already good list, with deterministic uniform error bounds. No union bound over choices of $H$ is required.

The simultaneous estimate (6) can thus be used for this seed, even though $H$ was fixed after seeing $A$. The absolute discrepancy is always at most $4K$. In its second term, replacing $2|R'|$ by $a$ costs at most $K/\sqrt k$ in mean since $\mathbb E\big|2|R'|-a\big|\le\sqrt k$. Averaging over the split and the seed therefore gives
\[
 \left|\mathbb E\left[\frac2n\sum_y f_{R',H}(y)\mathbf1_W(y)
               -\frac{at}{n}\frac{|W|}{n}\right]\right|
    \le u^\ell k^{-\beta}+O_{K,D}(k^{-10D}+k^{-1/2})=o(u^\ell).
\]
Write $X=f_{A,H}(y)$ and $c'=1-u$. In the joint experiment, for each fixed $y$ its $X$ witnesses use distinct rows and distinct columns. Hence the training-and-seed successes are independent at rate $u$. Conditional on a specified witness row being in $R'$, that witness cannot contribute to $W$, and the other $X-1$ independent trials are unchanged. It follows **exactly** that
\[
 \begin{split}
 \Pr(y\in W)&=u^\ell\binom X\ell(c')^{X-\ell},\\
 2\mathbb E[f_{R',H}(y)\mathbf1_W(y)]
        &=u^\ell \frac{(X)_{\ell+1}}{\ell!}(c')^{X-\ell-1}.
 \end{split}
\]
Zero coefficients count as zero. Substitution and division by $u^\ell/\ell!$ gives
\[
 \mathbb E_y (X)_{\ell+1}(c')^{X-\ell-1}
       =\frac{at}{n}\mathbb E_y (X)_\ell(c')^{X-\ell}+o(1).
\]
Both damping factors may be removed at cost $O_K(u\Lambda^{D+2})=o(1)$ by $X\le\Lambda$ and $1-(1-u)^j\le ju$ for $j\ge0$. We obtain the uniform recurrence
\[
            \mathbb E_y (X)_{\ell+1}
                =\frac{at}{n}\mathbb E_y (X)_\ell+o(1)
                                  \qquad(1\le\ell\le D).           \tag{7}
\]
Its base is $\mathbb E_y X=at/n$, and $at/n\le K$, proving the desired simultaneous estimates for good distinct $A$.

To deduce (4) for independent rows with replacement, couple them to a uniform distinct list by retaining the first occurrence of each row and replacing the repeated positions by a uniform ordered draw without replacement from rows absent from the original list. The output is uniform distinct by row-label symmetry. The number of replacements is at most $(\log k)^2$ outside a negligible event: the conditional repeat probability at each position is at most $k/n$, so the number is dominated by a binomial of mean at most $\log k$. Both lists satisfy the occupancy bound $\Lambda$ except with negligible probability. A replacement affects at most $2K m$ symbols, so the two full averaged factorial moments of degree $j$ differ by at most $O_K(k^{-1}(\log k)^2\Lambda^j)$ simultaneously over $H$, using the union of affected symbols and the two final occupancy bounds. This tends to zero. On all exceptional events the moments are at most $k^j$, proving (4) in expected supremum. All bounds were uniform in $a\le k$.

### 3.3. Truncation and union over descriptions

Fix $\eta>0$ and put $W=\lfloor k^{2\eta}\rfloor$. In (4), for $1\le j\le D$, replace $f$ by $\min(f,W)$. The expected error is still $o(1)$ uniformly: the omitted contribution is bounded above by $\mathbb E_y(f)_{j+1}/(W-j)$ for large $k$, and (4) controls its expected supremum. Changing one sampled row changes this truncated averaged factorial moment by $O_{K,D}(k^{-1+2\eta D})$ because at most $2K m$ symbols are affected. The same bound holds for the supremum discrepancy. For each fixed positive tolerance, bounded differences gives failure probability at most
\[
                       \exp(-\Omega(k^{1-4\eta D})).              \tag{8}
\]
In particular, if an independent training list $B$ and at most $\exp(k^{1-\sigma})$ possible descriptions specify dictionaries of size at most $m k^\mu$, we may take the union bound whenever $\sigma>4\eta D$. The **selected** description or subset $H$ need not be independent of $R$. What matters is that conditional on $B$ the family enumerated before seeing $R$ has the stated bound. We will apply this first to independent row lists at fixed split positions and only afterward condition on distinctness.

## 4. Detecting columns after deletion of their own influential rows

Fix an odd integer $J_0$ so large that
\[
           \sum_{i=0}^{J_0}(-z)^i/i!\ \ge\ e^{-K}/2
                                  \quad(0\le z\le K),           \tag{9}
\]
by uniform convergence; put $h=J_0+1$. From now on the precision integer $D\ge h+2$ is fixed until §6. Use $\mu$ from §3, and set
\[
 \omega=\mu/20,\quad \eta_0=\omega,\quad
 \eta_j=\frac{\eta_{j-1}}{100(D+1)}\quad(1\le j\le D),\quad
 \delta_D=\eta_D/100.
\]
For this $D$ suppose $k^2/\log k\le n\le k^{2+\delta_D}$. All constants in fixed-precision estimates may depend on $K,D$.

For distinct $S$ satisfying (3) and any $T$ of size at most $K m$, write $Z(y)=f_{S,T}(y)$. For each $x\in T$ define
\[
 w_s(x)=|L(s,T)\cap L(S,\{x\})|,\qquad
 I_x=\{s\in S:w_s(x)\ge k^{1-\omega}\}.
\]
Here $L(s,T)$ is the set of symbols of row $s$ on $T$. We have
\[
               \sum_{s\in S} w_s(x)
                = k+\sum_{u\in T\setminus\{x\}}d(x,u)
                \le k+K m(\log k)^2 .                           \tag{10}
\]
Call $x$ eligible when $|I_x|<h$. Importantly, the set $I_x$ depends on $x$, is always computed from **full** $S,T$, and is not changed when the columns are partitioned.

Let $p\in\{1/2,1/3,\ldots,1/D\}$. Split $S$ by independent coins into a held-out row set $R$ with probability $p$ and training set $B=S\setminus R$, of size $b$. The following detection statements are for the random split of **any given** such $S,T$. We will also use the high-probability spectral bound (2) for $B$ to limit dictionary sizes.

### 4.1. Detection by any surviving influential row

Independently sample a seed $U$ from $T$ at rate $k^{-\omega}$. Use the following dictionary, computed from $B,U$ only:
\[
 \mathcal D_*=\bigcup_{s\in B}\left\{x\in\mathcal C:
    |L(B,\{x\})\cap L(s,U)|\ge k^{1-2\omega}/4\right\}.           \tag{11}
\]
Except with negligible probability over split and seed, $|U|\le 2K m k^{-\omega}$ and all columns $x\in T$ with $I_x\cap B\ne\varnothing$ are in (11). Indeed for each $x\in T$ and $s\in I_x$, the at least $k^{1-\omega}$ matching symbols defining $w_s(x)$ correspond to distinct rows of $S$ in column $x$ and distinct columns of $T$ in row $s$. The two thinnings therefore give independent successes with probability $(1-p)k^{-\omega}$ on those symbols. Apply a binomial lower tail and a polynomial union bound, irrespective of whether $s$ survives. The size bound for $U$ follows by a binomial upper tail.

For any $B$ satisfying (2), and any seed of this size, the spatial baseline $b |U|/n$ is far below the threshold. For a fixed $s$ the sum over $x$ of the squared deviations from the baseline is at most $C k(\log k)^2 |U|$ by (2) applied to the indicator of $L(s,U)$. Consequently
\[
                   |\mathcal D_*|
                       \ll m k^{3\omega}(\log k)^2.              \tag{12}
\]
This uses only $b\le k$ and the sum over at most $k$ possible $s$. These size estimates are needed only for distinct $B$.

### 4.2. Reduced tests on eligible columns

Fix a partition $T=T_1\sqcup T_2\sqcup T_3$ allowing empty parts, a vector $\ell=(\ell_1,\ell_2,\ell_3)$ of nonnegative integers of total degree $d\le D$, and a level $1\le j\le D$. Write $\eta=\eta_j$, $\tau=k^{-\eta}$, $c=1-\tau$, and
\[
 \begin{split}
 F_i(y)&=f_{S,T_i}(y),\\
 P(y)&=c^{Z(y)-d}\prod_{i=1}^3\binom{F_i(y)}{\ell_i},\\
 F_{i,x}^-(y)&=f_{S\setminus I_x,T_i\setminus\{x\}}(y),\qquad
 Z_x^-(y)=\sum_i F_{i,x}^-(y),\\
 P_x^-(y)&=c^{Z_x^-(y)-d}\prod_{i=1}^3\binom{F_{i,x}^-(y)}{\ell_i}.
 \end{split}                                                     \tag{13}
\]
At every incidence $y=L(s,x)$, $s\in S$, of an eligible column, $Z-h\le Z_x^-\le Z-1$. Indeed at that symbol deleting a row costs at most one incidence and deleting column $x$ removes its unique incidence there. This remains true when $s\in I_x$.

The exceptional set for this test is the set of eligible $x$ with
\[
 \left|\frac1k\sum_{s\in S} P_x^-(L(s,x))-\mathbb E_y P(y)\right|
                                      >1/D .                    \tag{14}
\]
It is defined on the full sample, **before** splitting. We show that for this given partition and test the exceptional set is contained in the union of (11) and another short dictionary, except with negligible probability over the split and auxiliary seeds.

Sample independent column seeds $U_i\subseteq T_i$ at rate $\tau/(1-p)$, eventually below one. Their total size is at most $4K m\tau$ outside a negligible event. Compute
\[
 W=\{y:f_{B,U_i}(y)=\ell_i\ (i=1,2,3)\},
 \quad
 \mathcal D_j=\bigcup_i U_i\ \cup\
 \left\{x\in\mathcal C:
       \left|\frac1b\sum_{s\in B}\mathbf1_W(L(s,x))-\frac{|W|}n\right|
                                 >\frac{\tau^d}{2D}\right\}.      \tag{15}
\]
We restrict to $b\ge k/3$, failing with negligible probability. By (2) on $\mathbf1_W$ and $|W|\le n$,
\[
                  |\mathcal D_j|\ll_{K,D}
                           m(\log k)^2 k^{2D\eta}.                \tag{16}
\]

Here is the detection proof, including the influence estimates. It suffices to consider an eligible $x$ not in the seeds with $I_x\subseteq R$, since otherwise the seed itself or (11) suffices. Condition just on these two restrictions **for this one column**. All split coins off $I_x$ and all seed coins off $x$ retain their independent laws. Define
\[
       A_x=\frac1{(1-p)k}\sum_{s\in B}\mathbf1_W(L(s,x)),\qquad
       C=|W|/n .
\]
For a fixed symbol $y$, all potential witnesses in $(S\setminus I_x)\times(T\setminus\{x\})$ use distinct rows and columns, so their combined thinning is independent at rate $\tau$. Thus
\[
        \mathbb E\mathbf1_W(y)=\tau^d P_x^-(y).
\]
At $y=L(s,x)$ for $s\notin I_x$, no such potential witness uses row $s$ by row injectivity. Hence the indicator is independent of that row's split coin. The resulting expectations satisfy
\[
 \left|\mathbb EA_x-\frac{\tau^d}{k}\sum_{s\in S}P_x^-(L(s,x))\right|
                  \le h/k,\qquad
 |\mathbb EC-\tau^d\mathbb E_y P(y)|\le\frac{h|T|+k}{n}.             \tag{17}
\]
For the second bound at most $h|T|+k$ symbols are affected by deleting the indicated rows and column, and both scaled scores are probabilities. Both errors are $o(\tau^d)$.

Conditional on $B$, a seed-coin change at $u\ne x$ affects $A_x$ by at most $2d(x,u)/k$ and $C$ by at most $k/n=1/m$. The sums of squared sensitivities are $O_K(m(\log k)^4/k^2)$ and $O_K(1/m)$ respectively. Next consider the seed expectations as functions of the independent split coins off $I_x$. Changing the coin at $s'$ affects the seed expectation of $A_x$ by at most
\[
                     C_1(1+\tau w_{s'}(x))/k .
\]
Indeed the outer sum changes by at most one term, and only symbols in $L(s',T)\cap L(S,\{x\})$ could otherwise have their indicator changed. For each such symbol this requires the corresponding column to be seeded, of probability at most $2\tau$. The corresponding sensitivity for $C$ is at most $|T|/n\le K/k$. By (10) and $w_{s'}(x)< k^{1-\omega}$ off $I_x$, the sum of squared sensitivities for the seed expectation of $A_x$ is at most
\[
      C_K\left(k^{-1}+\tau^2 k^{-\omega+\delta_D}(\log k)^2\right).
\]
All four squared-sensitivity bounds are $o(\tau^{2d})$ by a fixed power of $k$, since $2D\eta_1<\omega/10$. Bounded differences at each stage gives deviations below $\tau^d/(16D)$ from the corresponding expectations except with negligible probability. The same size tolerance suffices for the change from $(1-p)k$ to $b$ in the denominator, by the independent coins, since at most $h$ coins were fixed. Combining with (17) proves (15) detects (14) under the indicated restrictions. Summing these individual failure probabilities over $x\in T$ proves the simultaneous assertion. No common deleted row set and no independence across column tests were assumed.

## 5. A finite hierarchy and deterministic good samples

We specify the event transferred to a selected cover. For each level $j$, enumerate all dictionaries consisting of (11) and at most one dictionary (15) from each earlier level $i<j$. Enumerate all possible seed labels satisfying the respective size limits, and all allowed test degrees and vectors $\ell$; the partition that produced the seeds need not be encoded. Keep only unions of size at most $m k^\mu$. For a distinct $B$ satisfying (2) with $b\ge k/3$, (12) and (16) ensure that every required union is kept for all sufficiently large $k$. The log-count, for any $B$, is bounded by
\[
                  O_{K,D}(m k^{-\eta_{j-1}}\log k)
                          \le k^{1-\eta_{j-1}/2}.                \tag{18}
\]
Here the high-row seed uses $\eta_0=\omega$, and $m\le k^{1+\delta_D}$. By definition $\eta_{j-1}/2>4D\eta_j$.

For a distinct row set $S$, call a split good at precision $D$ if (2) holds for $B$, $b\ge k/3$, $\big||R|/k-p\big|\le k^{-1/4}$, and, for every level $j$, every retained dictionary and every subset $H$ thereof with $|H|\le K m$, the following hold simultaneously for $1\le i\le D$:
\[
 \left|\mathbb E_y\big(\min(f_{R,H}(y),W_j)\big)_i
                    - (|R|\,|H|/n)^i\right|\le 1/D,\qquad
                       W_j=\lfloor k^{2\eta_j}\rfloor .           \tag{19}
\]
This event does not depend on $T$. In the independent-with-replacement model first fix the split positions. The rows on $R$ remain independent uniform conditional on $B$. Thus (8), (18) and a union bound give (19) outside a negligible event. For this intermediate statement one may discard any oversized dictionary, and use the same definitions with position multiplicities. The remaining events hold outside negligible probability by (2) and binomial tails. Condition on distinctness and use Markov's inequality on the conditional split failure probability. Consequently the following property holds with negligible failure probability for the random distinct $S$, uniformly in $n,L$:

**Good sample property.** Condition (3) holds, and for every listed $p$ the probability over the split that it is not good is at most $k^{-4D}$.

Now fix any good sample $S$ and suppose $T$ is a cover of size at most $K m$. Let
\[
                   Q_0=\{x\in T: |I_x|\ge h\}.
\]
At step $j=1,\ldots,D$, choose the test at level $j$ maximizing the number of **additional** exceptional columns in (14), over all partitions and test degrees, and add these columns to $Q_{j-1}$ to get $Q_j$. All choices are made on the full deterministic $S,T$, not on a random split. The sets are nested. At some $j$ at most $K m/D$ columns are added. Fix such a level and put
\[
        Q=Q_{j-1},\quad V=T\setminus Q,\quad
        \tau=k^{-\eta_j},\quad c=1-\tau,\quad W_*=W_j .
\]
Every $x\in V$ is eligible. We have simultaneously the following two statements.

**Residual tests.** For every partition and degree vector at the fixed level $j$, all but at most $K m/D$ columns of $V$ satisfy the reverse weak inequality to (14). The exceptional columns can be different for each test.

**Captured comparisons.** For a random split at any listed $p$, put
\[
       H(R)=(Q\setminus Q_0)\ \cup\
                    \{x\in Q_0:I_x\cap B\ne\varnothing\}.         \tag{20}
\]
Except with split probability at most $2k^{-4D}$ for sufficiently large $k$, (19) holds for this $H(R)$ with cap $W_*$. Indeed use the seeds for (11) and for the at most $D-1$ fixed tests that captured the eligible columns of $Q$. By §4, except with negligible probability over split and seeds, (20) is contained in their dictionary union. Thus except with negligible split probability such a union exists. On a good split it was enumerated before the held-out rows were revealed, so (19) applies to **every** subset, including this one. This is why the potentially vast number of partitions and full covers causes no additional union bound.

## 6. Compactness and the occupancy on the captured columns

It suffices to show that for some fixed $D\ge h+2$ and all sufficiently large $k$, throughout that precision's range of $n$, no good sample has a cover of cost at most $K$. Otherwise choose one such deterministic example for every $D\to\infty$, with $k$ arbitrarily large at that $D$. Require all preceding fixed-$D$ estimates, $k^{\eta_D}\ge D$, and $k\to\infty$. We reason along this sequence. This order of quantifiers will give a **fixed** exponent $\delta_D>0$, not just a conclusion for a sequence of shrinking exponents.

Let $\mathbb E_y$ continue to mean the uniform symbol law in the selected deterministic example. Write
\[
 X_k=f_{S,Q}(y),\quad Y_k=f_{S,V}(y),\quad Z_k=X_k+Y_k,\qquad
 q_k=|Q|/m,\quad v_k=|V|/m .
\]
The notation $k$ indexes the chosen examples. These counts have bounded first moments since $\mathbb E_y Z_k=q_k+v_k\le K$. Take a subsequence along which
\[
            q_k\to q,\quad v_k\to v,\quad
                       (X_k,Y_k)\Rightarrow(X,Y)                 \tag{21}
\]
on the discrete nonnegative integer lattice. Coverage implies $X+Y\ge1$ almost surely. Also $\tau\to0$ and $W_*\to\infty$.

### 6.1. Testing factorial moments from a split

For fixed $p=1/b_0$ with integer $b_0\ge2$ (eventually listed), let $U_k=f_{R,H(R)}(y)$ and $\widehat U_k=\min(U_k,W_*)$. Average independently over the split and symbol. For every fixed $i\ge1$, (19)–(20) imply
\[
          \mathbb E(\widehat U_k)_i
                =p^i\,\mathbb E (|H(R)|/m)^i+o(1).               \tag{22}
\]
Indeed outside the good events all counts are bounded by $k$ and their fixed powers are absorbed by $2k^{-4D}$. The difference between $|R|/k$ and $p$ on a good split is negligible. As $H(R)\subseteq Q$ and each $x\in Q_0$ is omitted with probability at most $p^h$,
\[
              0\le q_k^i-\mathbb E (|H(R)|/m)^i
                       \le i K^i p^h .                           \tag{23}
\]
In particular every fixed power of $\widehat U_k$ is uniformly integrable by (22) at higher orders.

Fix the symbol $y$. For each ordered tuple of $i$ distinct incidences from $Q$ at $y$, the corresponding rows are distinct. Conditional on these $i$ rows all being held out, any one specified column of $Q_0$ has probability at most $p^{h-i}$ of having **all** its influential rows held out, for $i<h$. Other columns of $Q$ are always in (20). Therefore, without any independence between inclusion decisions,
\[
   p^i(1-i p^{h-i})(X_k)_i
     \ \le\ \mathbb E_R[(U_k)_i\mid y]\ \le\ p^i (X_k)_i
                                      \qquad (1\le i<h).          \tag{24}
\]
For $i=1$ and $p=1/2$ this gives $\mathbb E_R[U_k\mid y]\ge X_k/4$. Since $U_k\le X_k$ we have, also at $X_k=0$,
\[
              \Pr_R(U_k\ge X_k/8\mid y)\ge1/8.                  \tag{25}
\]
By (22), (25) bounds every fixed moment of $\min(X_k,W_*)$ uniformly. It follows that
\[
               \mathbb E_y[X_k^i c^{Z_k}]=O_i(1)
                                 \qquad(i\text{ fixed}).          \tag{26}
\]
Indeed $c^{Z_k}\le e^{-\tau X_k}$, and for $x>W_*=\lfloor\tau^{-2}\rfloor$ the quantity $x^i e^{-\tau x}$ is bounded for large $k$. Constants in these limiting arguments may depend on $K,h$.

For (24) in the limit one must not simply drop the cap. First restrict to $X_k\le M$ for a fixed integer $M$; the cap is then inactive eventually. In (22) the contribution of $X_k>M$ is uniformly small as $M\to\infty$, by the uniform integrability and $\Pr(X_k>M)\le K/M$. The limiting $X$ has every finite moment by the capped bounds. Applying (21) on the finite range, then sending $M$ to infinity and using (22)–(24), gives for $1\le i<h$
\[
 q^i-i K^i p^h\ \le\ \mathbb E(X)_i,\qquad
              (1-i p^{h-i})\mathbb E(X)_i\le q^i .
\]
Send $p$ to zero through the indicated reciprocal integers. Thus $\mathbb E(X)_i=q^i$ for $1\le i\le J_0$. Odd inclusion-exclusion gives
\[
                 \Pr(X=0)\ \ge\ \sum_{i=0}^{J_0}(-q)^i/i!
                            \ \ge\ e^{-K}/2.                     \tag{27}
\]

We also have exponential moments for $X$. Along a further subsequence at $p=1/2$, $\widehat U_k$ has an integer-valued weak limit $U$. By (22) and uniform integrability, $\mathbb E(U)_i\le(K/2)^i$ for every $i$, hence $\mathbb E(1+t)^U\le e^{Kt/2}$ for $t>0$ by the nonnegative binomial expansion. From (25), for fixed integer $a\ge1$ and $W_*\ge a$, $\Pr(X_k\ge8a)\le8\Pr(\widehat U_k\ge a)$. Passing to the limit proves the assertion.

## 7. The residual reduced-incidence identity

The remaining problem is that a negligible fraction of columns could in principle carry very large higher moments on a few symbols. We compare measures using **the same damping $c^{Z_k}$ for the entire cover** and a nested sequence of residual column sets. No uniform high-moment estimate for $Y_k$ without damping is assumed.

### 7.1. Nested moment bounds

Put $V_0=V$, $Y_{k,0}=Y_k$. For $r=1,\ldots,D$ choose the test with class $V_{r-1}$ of degree $r$ and the other degrees zero; use $Q$ and the remaining columns as the other two classes. Thus the full test is
\[
                      \binom{Y_{k,r-1}}r c^{Z_k-r}.
\]
Remove from $V_{r-1}$ all exceptional columns of (14) for this test to obtain $V_r$, and set $Y_{k,r}=f_{S,V_r}(y)$. By the residual property of §5, for each fixed $r$,
\[
       |V\setminus V_r|/m\le rK/D=o(1),\qquad
       \Pr_y(Y_{k,r}\ne Y_k)\le\mathbb E_y(Y_k-Y_{k,r})=o(1).
                                                                   \tag{28}
\]
We claim, for every fixed $r\ge0$,
\[
                      \mathbb E_y[Y_{k,r}^{\,r+1} c^{Z_k}]
                                 =O_r(1).                         \tag{29}
\]
The base follows from the first moment. If it holds for $r-1$, the mean full test above is bounded. Every column remaining in $V_r$ has reduced incidence average bounded by this mean plus $1/D$. Sum over those columns and divide by $m$. For each $y$ and each of its $Y_{k,r}$ such incidences, deleting $I_x$ and $x$ leaves at least $(Y_{k,r}-h)_+$ witnesses in class $V_{r-1}$, and $c^{Z_x^-(y)-r}\ge c^{Z_k}$. Thus
\[
             \mathbb E_y\!\left[Y_{k,r}
                    \binom{(Y_{k,r}-h)_+}r c^{Z_k}\right]=O_r(1).
\]
This bounds (29), because the polynomial factor grows as the $(r+1)$st power divided by $r!$ and $h$ is fixed. This proves the induction.

### 7.2. A finite measure on pairs of occupancies

For $x\in V_r$ and $y=L(s,x)$ define the reduced counts
\[
 X^-_x(y)=f_{S\setminus I_x,Q}(y),\qquad
 Y^-_{x,r}(y)=f_{S\setminus I_x,V_r\setminus\{x\}}(y).
\]
Use the finite measures on $\mathbb Z_{\ge0}^2$
\[
       \nu_{k,r}=\frac1n\sum_{x\in V_r}\sum_{s\in S}
             c^{Z_k(y)}\,\delta_{(X^-_x(y),Y^-_{x,r}(y))},
                   \qquad y=L(s,x).                              \tag{30}
\]
Here $Z_k(y)=f_{S,T}(y)$, including columns omitted from $V_r$. Even the positions $s\in I_x$ are sampled as incidences in (30); deletion is applied to the *counts* at their symbols. All measures have mass at most $K$. We assert that for every fixed $r\ge1$ the difference between $\nu_{k,r}$ and $\nu_{k,0}$ tends to zero in total variation. The mass of omitted incidences is at most $|V\setminus V_r|/m$. For retained incidences a changed mark requires $Y_{k,r}(y)\ne Y_k(y)$. Their mass is at most
\[
       \mathbb E_y[Y_{k,r} c^{Z_k}\mathbf1_{\{Y_{k,r}\ne Y_k\}}]
                    =o(1)
\]
by (28), (29) and Cauchy–Schwarz. This establishes the claim even if the omitted set carries very high uniform-symbol moments.

The measures $\nu_{k,1}$ are tight by (26), (29) and the bound
\[
    \int (u+w)\,d\nu_{k,1}(u,w)
      \le \mathbb E_y[Y_{k,1}(X_k+Y_{k,1})c^{Z_k}]=O(1).
\]
Extract a subsequence with common finite weak limit $\nu$ for all fixed $r\ge0$. The crucial identity is the equality of finite measures
\[
                            \nu=v\,\mathcal L(X,Y).              \tag{31}
\]
In particular this is a statement about the *joint* occupancy law, not just two marginal comparisons or a claim of independence.

Fix $i,j\ge0$ and use any fixed $r>i+j+1$. Set $d=i+j$. Apply the residual property to the partition $Q,V_r,T\setminus(Q\cup V_r)$ and degrees $i,j,0$. The full test is
\[
             \binom{X_k}i\binom{Y_{k,r}}j c^{Z_k-d}.
\]
It has mean tending to $\mathbb E[\binom Xi\binom Yj]$. Indeed (21), (28), tightness of $Z_k$ and $\tau\to0$ give convergence in law of the test, and (26), (29) give uniform integrability. Explicitly any fixed polynomial of total degree at most $d+1$ in $X_k,Y_{k,r}$ times $c^{Z_k}$ is uniformly integrable, by the higher weighted moments and $0<c^{Z_k}\le1$.

Summing the corresponding reduced tests over $x\in V_r$ as in (30), the total error from nonexceptional columns is at most $K/D$. The exceptional columns have size at most $K m/D$. Their full-mean contribution is $o(1)$. Their reduced contributions are supported on symbols hit by at least one of them, of uniform probability at most $K/D$. On this support the sum per symbol is bounded by
\[
             c^{-h-d}Y_{k,r}(X_k+Y_{k,r}+1)^d c^{Z_k},
\]
since $Z_k-h\le Z_x^-\le Z_k-1$. Its uniform integrability just proved gives exceptional contribution $o(1)$. The same exponent comparison shows that replacing the reduced-test weights $c^{Z_x^--d}$ by $c^{Z_k}$ throughout changes the answer by $o(1)$. Finally, moments up to degree $d$ pass from $\nu_{k,r}$ to $\nu$: the integral of $(u+w)^{d+1}$ is at most $\mathbb E_y[Y_{k,r}(X_k+Y_{k,r})^{d+1}c^{Z_k}]$, bounded by (26), (29) since $r+1\ge d+2$. As $|V_r|/m\to v$, we obtain
\[
        \int\binom ui\binom wj\,d\nu(u,w)
                      =v\,\mathbb E\!\left[\binom Xi\binom Yj\right]
                                    \qquad (i,j\ge0).             \tag{32}
\]

To justify determination by these moments, note for any fixed $j\ge1$ and $r>j+1$ that
\[
 \begin{split}
       v\,\mathbb E Y^j=\int w^j\,d\nu(u,w)
            &\ge \mathbb E[Y (Y-h)_+^j].
 \end{split}
\]
Indeed the finite-$k$ lower bound in (30) is $\mathbb E_y[Y_{k,r}(Y_{k,r}-h)_+^j c^{Z_k}]$, and one can first truncate and then use (21), (28). The equality follows from (32) by polynomial linearity. Bernoulli's inequality gives
\[
                  \mathbb E Y^{j+1}\le(v+jh)\mathbb E Y^j .
\]
Thus $Y$ has a positive exponential moment radius since $\mathbb EY\le K$. So does $X+Y$ by Cauchy–Schwarz and §6.1. Equation (32) gives all polynomial moments of $\nu$ as well; expanding the nonnegative exponential of a small positive multiple of $u+w$ shows it is integrable also for $\nu$. The two bivariate moment generating functions agree near zero, proving (31). This includes $v=0$, when already the total mass vanishes.

### 7.3. Contradiction at the least residual occupancy

By (27) and $X+Y\ge1$, there is a smallest integer $j_*\ge1$ with $\Pr(X=0,Y=j_*)>0$. At any finite-$k$ symbol with $X_k=0,Y_k=j_*$, each of the $j_*$ incidences from $V$ gives $X^-_x=0$ and $Y^-_{x,0}\le j_*-1$. This is pointwise even though each column has its own deletion set. In (30) with $r=0$ all these contributions have weight $c^{j_*}$, so
\[
    \nu_{k,0}(\{0\}\times\{0,\ldots,j_*-1\})
           \ge j_*c^{j_*}\Pr_y(X_k=0,Y_k=j_*).
\]
Both sides pass to the limit on the discrete space, with $c^{j_*}\to1$. The resulting strictly positive lower bound contradicts (31) and minimality of $j_*$. This rules out the sequence in §6. Hence at some fixed precision $D$ every good sample precludes the specified cover for all large $k$ in the range of that precision. Taking $\delta(K)=\delta_D$ and using the negligible good-sample failure probability proves the theorem. $\square$

## 8. Scope and comparison

[Bollobás–Janson–Riordan, Remark 4.3](https://arxiv.org/pdf/0910.3815#page=10) credits D. J. Newman for the read-degree estimate. For fixed cost $K$ the direct exponential penalty there is of order $k$, whereas the log-count of possible centers is of order $(n/k)\log k$. The present fixed-dictionary moments, influence deletion and joint incidence identity are intended to address that entropy obstruction. The [earlier above-square argument](ABOVE-SQUARE.md) gives a small **fixed** gap from efficiency one out to $k^{17/8}/(\log k)^4$, a different tradeoff. This manuscript does not claim that entire wider interval for each fixed budget.

[Green, Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20) discusses in particular prime order at the square root, a budget of $100$ and the $1.01$ variant. [Jordan](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632) already addresses the fixed $100$ budget. [jbasdekis7, OMA PR 205595](https://github.com/lefttosolve2/open-math-agents/pull/205595), building on Jordan, gives failure of **every fixed budget** at the prime square-root endpoint; there are also general finite-abelian ingredients in this line. Neither that endpoint nor refutation of a universal formulation via the endpoint is claimed here. The additional content is a budget-dependent positive power interval **above** the square in arbitrary fixed Latin squares, including $n/k^2\to\infty$, with uniform high-probability bounds. A targeted search did not identify an earlier result with this scope. The logarithmic-order question in Question 7.4 is not resolved.
