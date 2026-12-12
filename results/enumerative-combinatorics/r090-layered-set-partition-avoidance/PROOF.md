# A relative asymptotic for avoiding layered set partitions

Fix a layered partition with successive block sizes $r_1+1,\ldots,r_s+1$. An occurrence in a partition of $[n]$ is a subsequence of its block labels consisting of $r_1+1$ equal labels, followed by $r_2+1$ equal labels, and so on, with the $s$ labels pairwise distinct. Let $B_n$ count partitions avoiding this pattern, and $d=\sum r_i\ge2$.

[Alweiss (2016)](https://arxiv.org/abs/1608.02279) obtained the leading logarithm for layered partitions. [Gunby and Pálvölgyi (2017), §10, p. 19](https://arxiv.org/pdf/1707.07809#page=19) ask about the correct exponential factor for set partition avoidance. For the entire layered family above we obtain
$$
 B_n=(n!)^{1-1/d}\big((d a)^{1/d}+o(1)\big)^n,
 \qquad a=\prod_{i:r_i>0}\frac{(r_i/d)^{r_i}}{r_i!}.                  \tag{1}
$$
When all $r_i\ge1$ we give a relative equivalent below. The [general relative equivalent](singletons.md) includes singleton blocks. In the case below the argument also shows that almost every avoider avoids even if the labels of the groups in an occurrence need not be distinct.

## 1. The capped count

First assume all $r_i\ge1$. Write a partition as a word of block labels taken up to relabeling. Consider decompositions
$$
                   U_1 x_1 U_2 x_2\cdots x_{s-1} U_s
$$
where the $x_i$ are distinct marked labels, every label occurs at most $r_i$ times in $U_i$, and $x_i$ occurs exactly $r_i$ times in $U_i$ for $i<s$. Call the number of these partitions $F_n$. The decomposition is unique since the displayed markers are successive earliest completions of groups of the required sizes, allowing repeated group labels. No final group is possible, so $F_n\le B_n$.

Set $E_r(y)=\sum_{j=0}^r y^j/j!$ and, for $p$ on the probability simplex in $s$ coordinates, put
$$
 H(z,p)=\prod_i E_{r_i}(zp_i)-1,\qquad
 J(z,p)=\prod_{j<s}\left(\frac{(zp_j)^{r_j}}{r_j!}
                              \prod_{i\ne j}E_{r_i}(zp_i)\right).
$$
Then
$$
 F_n=n![z^{n-s+1}]\int_{\Delta} e^{H(z,p)}J(z,p)\,dp,               \tag{2}
$$
where $dp$ denotes ordinary measure in the first $s-1$ coordinates, with mass one in dimension zero. Indeed before substituting $y_i=zp_i$, the product of truncated exponentials minus one describes a single unmarked block, and exponentiating takes an unordered set of them. The marked blocks have the specified counts and are distinguished by their marker positions. At interval lengths $t_i$, the coefficient must be multiplied by $\prod t_i!$ to assign actual positions. This follows in (2) from the simplex integral $\int\prod p_i^{t_i}\,dp=\prod t_i!/(\sum t_i+s-1)!$.

Write $h(p)=\prod_i(p_i^{r_i}/r_i!)$, and $p_*=(r_i/d)_i$. Thus $h(p_*)=a$. Use the positive radius $R$ and point $p_R$ specified for large $n$ by
$$
 \nabla_p H(R,p_R)=0,\quad p_R\to p_*,
 \qquad R H_z(R,p_R)=n-s+1,\qquad R\sim(n/(da))^{1/d}.
$$
The gradient is in simplex coordinates. Let $Q=-\nabla_p^2 h(p_*)/(da)$ and use determinant one in dimension zero. Our relative equivalent is
$$
 \boxed{\displaystyle
 B_n\sim
 n! R^{-n+s-1}e^{H(R,p_R)}J(R,p_R)
       \frac{(2\pi/n)^{(s-1)/2}}{\sqrt{\det Q}\sqrt{2\pi d n}}.}    \tag{3}
$$

## 2. The saddle estimate

First we prove (3) for $F_n$. The homogeneous leading part $h$ has unique maximum at $p_*$ and negative definite Hessian there by strict concavity of its logarithm with negative definite Hessian. Since $R^{-d}H(R,p)$ is polynomial in $1/R$ and $p$, the implicit function theorem gives a unique nearby critical point analytic in $1/R$, also the global maximum for large $R$. Along this branch $R H_z(R,p_R)=daR^d+O(R^{d-1})$ with differentiated expansion, giving the radius and its uniqueness near the proposed scale.

In Cauchy's integral set $z=R e^{i\theta}$. Outside a small fixed neighborhood of $p_*$ the real part of $H$ loses $\Omega(n)$ from the maximum by positivity of the coefficients. Inside that neighborhood the terms of degrees $d$ and $d-1$ have coefficients bounded below. Thus away from a small neighborhood of $\theta=0$ the loss is at least $\Omega(R^{d-1})$, since $1-\cos(d\theta)$ and $1-\cos((d-1)\theta)$ cannot vanish together there. Near zero the loss is at least $c n(\theta^2+|p-p_R|^2)$ by the degree $d$ term and the uniform negative Hessian bound. The prefactor $J$ divided by its value at the saddle is uniformly bounded.

Rescale the deviations by $\sqrt n$. The linear terms in $H-i(n-s+1)\theta$ vanish. The negative second derivatives divided by $n$ converge to $d$ in the angular direction and $Q$ in the simplex directions, with mixed terms tending to zero since $\nabla h(p_*)=0$. Third derivatives are $O(n)$ and the prefactor ratio tends to one locally. Gaussian integration with the preceding domination proves (3) for $F_n$. Stirling gives (1) for $F_n$.

We also need the ratio bound
$$
                       F_{m-1}/F_m=O(m^{-(1-1/d)}).                 \tag{4}
$$
Indeed the radius and point extend smoothly to real $m$ large. The derivative in $m$ of $H(R,p_R)-(m-s+1)\log R$ is $-\log R$ by stationarity. The remaining factors except $m!$ are asymptotic to constants times powers of $m$, proving (4).

## 3. Greedy distinct labels

On any genuine avoider greedily take the earliest completion of each next required group using a label different from all previously selected ones, stopping when impossible. This is only a necessary test for avoidance. The resulting decomposition has $j-1$ markers and $j\le s$ intervals as above. All unmarked labels have at most $r_i$ occurrences in interval $i$. The marker label $x_i$ has exactly $r_i$ occurrences in its own interval and is capped in every earlier one, but may be over the cap in later intervals.

Some crude estimates separate negligible cases. If there are $m$ unmarked positions in $b$ unmarked blocks then $b\ge m/d$. For fixed $m,b$, the possibilities are at most
$$
                         \exp(O(n)) n^{m-b}.                       \tag{5}
$$
Indeed record interval divisions, marked positions and marked letters in exponential cost, then use at most $b^m/b!$ unmarked partitions into $b$ blocks. This includes the empty case. If $j<s$ we may replace $d$ by the smaller sum of the first $j$ caps, so those cases are negligible relative to $F_n$. Also for any small fixed $\epsilon>0$ the cases
$$
                  n-m>\epsilon n\quad\text{or}\quad db-m>\epsilon n
$$
are negligible by (5), costing a fixed positive multiple of $n\log n$ in the logarithm relative to $F_n$.

For the remaining words $j=s$. Call an unmarked block full if it attains its cap in every interval. All but at most $\epsilon n$ unmarked blocks are full. Thus each interval has at least $c n$ unmarked positions for a fixed $c>0$, and at most $d\epsilon n$ of these come from nonfull blocks. By taking $\epsilon$ sufficiently small we may use the same $c$ throughout.

## 4. Boundary windows

Read only the unmarked subsequence in each interval. For $1\le w\le\delta n$ call the first and last $w$ unmarked letters its left and right windows, respectively, with $\delta$ a sufficiently small fixed constant. Require the following property.

* For each $i<s$, the left window of interval $i+1$ contains at least $2s$ distinct full labels whose occurrences in interval $i$ all lie outside its two windows.
* For each $i>1$, the right window of interval $i-1$ contains at least $2s$ distinct full labels whose occurrences in interval $i$ all lie outside its two windows.

Under independent uniform orderings of the unmarked letters in each interval with their interval multiplicities fixed as above, the probability of failure at $w$ is at most $C e^{-c' w}$. Indeed for one requirement expose the two windows of interval $i$ first. At most $2w$ labels are disqualified by them. In the neighboring interval expose the specified window successively. At each draw fewer than half the remaining letters are unusable due to nonfull labels, disqualified labels or previously drawn labels, since their number is at most $d(\epsilon n+3w)$ and there are at least $cn-w$ remaining. This gives the bound by binomial comparison and a union bound, uniformly in the multiplicities. The same calculation applies to a uniformly chosen capped word conditional on its multiplicities, since marker positions at the interval boundaries are fixed and there are no order restrictions inside the intervals. If needed, assign auxiliary names to the unmarked blocks uniformly before conditioning.

Let $W$ be the first successful width up to $\lfloor\delta n\rfloor$, or infinity if none. The preceding bound controls $\Pr(W>w)$ without any monotonicity assumption. If $W$ is finite, consider the interior of interval $j$ strictly between its $W$-th unmarked position from each end. No marked label can occur there more than $r_j$ times in a genuine avoider. Otherwise use it for group $j$. For each earlier group $i$ take all $r_i$ interior occurrences of a candidate full label in interval $i$ and one occurrence in the left window of interval $i+1$. For each later group $i$ take one occurrence in the right window of interval $i-1$ and all $r_i$ interior occurrences in interval $i$. These choices are in the required order, and all labels can be kept distinct by the candidate counts. This would give a forbidden occurrence.

Consequently if a marked label exceeds a cap we can delete exactly the excess occurrences, using only the portions outside the interiors. We never delete a marker or any occurrence from its own interval. When $W=\infty$ we instead delete excess occurrences arbitrarily. In either case deleting $k$ letters yields a capped word counted by $F_{n-k}$ with the same marked labels and unmarked subsequences. In particular $W$ is unchanged, using the original cutoff $\lfloor\delta n\rfloor$ when measuring the shorter word. In what follows we only need $1\le k\le\epsilon n$.

For finite $W=w$ the $k$ deleted letters can be reinserted in at most
$$
                          C_1^k \binom{k+C_2(w+1)}k
$$
ways. There are $O(w+1)$ eligible gaps across all intervals, since each remaining interval has only boundedly many marked letters inside it, and every inserted letter has one of the marked names. Distribute the insertions into gaps in their final order. By the exponential tail, the average of this bound over the eligible capped words of size $n-k$ is at most $C_3^k$. More explicitly, condition only on multiplicities satisfying the stated bounds on $m,b$ with the original $n$. Sum against $C e^{-c'(w-1)}$ and use $\binom{k+C_2(w+1)}k\le z^{-k}(1+z)^{k+C_2(w+1)}$ with fixed sufficiently small $z>0$. Thus the finite-width contribution with deletions is at most
$$
                   \sum_{1\le k\le\epsilon n}C_3^k F_{n-k}=o(F_n)
$$
by (4). For infinite width the number of reconstructions is at most $C_1^k\binom{n+s}k$ using all gaps, and the probability is $O(e^{-c'' n})$. By (4) the ratio of this contribution to $F_n$ is bounded by
$$
          O(e^{-c''n})\sum_{k\le\epsilon n}\binom{n+s}k
                       (C n^{-(1-1/d)})^k=o(1).
$$
All conditional probability bounds used here are for capped words before any restriction on the success of the original greedy procedure, so these estimates may overcount but cannot omit reconstructions. This proves $B_n\sim F_n$.

## 5. Singleton blocks

When some $r_i=0$, retain just the positive caps, say $r'_1,\dots,r'_b$ in their original order. A lower bound comes from partitions admitting a cut into $b$ intervals with these caps on every label. Insert empty intervals for the missing zero caps. To see avoidance, after completing group $i$ even with repetitions allowed one must have passed the end of interval $i$, inductively, which is impossible for the final group. The number of partitions with a chosen division into intervals is
$$
              (n+b-1)![z^n]\int_{\Delta_{b-1}}
                 \exp\left(\prod_i E_{r'_i}(zp_i)-1\right)\,dp
$$
by the same simplex calculation. Forgetting the cuts costs at most a polynomial. Section 2 applies with prefactor one and gives the exponential factor (1).

Conversely the distinct greedy procedure in §3 removes at most $s-1$ entire marked blocks, leaving a word satisfying these interval caps, using empty intervals as needed if the greedy procedure stopped early. If $k$ positions are removed, record them and their marked names in at most $\binom nk s^k$ ways. For any fixed $\eta>0$ the bound just proved for the count with cuts gives an upper bound
$$
          C_\eta\sum_{k=0}^n\binom nk s^k ((n-k)!)^{1-1/d}
                         ((da)^{1/d}+\eta)^{n-k}.
$$
Since $n!/(n-k)!\ge(n/e)^k$, the sum is at most $(n!)^{1-1/d}((da)^{1/d}+\eta)^n \exp(O_\eta(n^{1/d}))$. Let $\eta$ decrease to zero. This proves (1).

## Prior scope

Alweiss, Theorem 2, gives the exponent $1-1/d$ on the $n\log n$ scale. Gunby and Pálvölgyi, Theorem 3.2, give bounds up to exponential factors for general single-pattern avoidance. Their §10 asks for the correct exponential factor in simple cases and existence more generally. The conclusions here concern the layered case. The one-block case reduces to classical partitions with bounded block size and we claim no novelty for it. The separate result in this project about classes of permutation tuples concerns their different question on page 20.

We checked the two project collections and searched zbMATH, DataCite, GitHub README results and Zenodo with terms including layered set partitions, layered patterns, Klazar avoidance, set partition asymptotics, permutability, Gunby and Pálvölgyi. We found no matching general layered equivalent. These checks are incomplete and some queries failed.
