# The polluted threshold-two critical closed density tends to one

Let \(q_c(d)=\inf\{q:\phi_d(0+,q)=0\}\) for threshold-two polluted bootstrap percolation on \(\mathbb Z^d\), where \(\phi_d(p,q)\) is the eventual occupation probability of the origin when sites are independently closed with probability \(q\), initially occupied with probability \(p\), and otherwise open but vacant. For the modified rule the two occupied neighbors must be in different coordinate directions; the standard rule can use any two distinct neighbors. For both rules, in all sufficiently large dimensions,
\[
 \frac{1}{2d-1}\ \le\ 1-q_c(d)\
       \le\ C\left(\frac{\log d}{d}\right)^{1/4}.                   \tag{1}
\]
In particular \(q_c(d)\to1\), answering the first part of [Gravner–Holroyd (2019), §6(iv)](https://www.math.ucdavis.edu/~gravner/papers/pbtwo-rev-sub.pdf#page=20), with quantitative one-sided progress on its rate question. The powers in (1) do not match, so the sharp rate is not claimed. More quantitatively, if \(s=1-q\ge C(\log d/d)^{1/4}\), then \(\phi_d(0+,q)\ge s/2\) for the modified rule and hence for the standard rule. The input is [their Theorem 1](https://www.math.ucdavis.edu/~gravner/papers/pbtwo-rev-sub.pdf#page=2) for the three-dimensional modified threshold-two process; its low-pollution hypothesis is not itself a high-dimensional assertion as \(q\to1\). Focused searches for this explicit problem, including the later primary polluted-bootstrap papers and Holroyd's 2024 workshop report, found no matching large-dimension result.

## 1. Auxiliary Hamming layers and a deterministic activation rule

Write \(m=d-3\) and reserve the first three coordinates for \(\mathbb Z^3\) coarse sites. Let \(K=\lceil4/s\rceil+1\), assuming \(K\le m/2\) as will hold under the hypothesis. Within each coarse site \(x\) use the two layers of auxiliary labels \(S\subset[m]\), \(|S|=K-1\) or \(K\), represented by their binary indicator vectors. Call labels of size \(K-1\) parents, and labels of size \(K\) children, with a child's parents its distinct one-element deletions. The blocks for distinct \(x\) are disjoint subsets of the original lattice. Each coarse neighbor gives original neighbors with identical auxiliary labels. We may translate the auxiliary coordinates so that a chosen parent in block \(0\) is the original origin.

A block is called active if all its open parents and all its open children having at least two open parents are occupied. For \(x\), call the pollution configuration good if the following holds for every parent label \(S\) and every pair \(y,z\) of coarse neighbors of \(x\) in distinct coordinate directions. There are at least two different \(\ell\notin S\) such that, for \(T=S\cup\{\ell\}\),
* the child \(T\) is open in all three blocks \(x,y,z\);
* in each of \(y,z\), at least two parents of \(T\) other than \(S\) are open.

This property depends only on the open/closed marks. If \(x\) is good and \(y,z\) are already active, the two selected children for each parent \(S\) become occupied at \(x\), using the two occupied neighbors in the distinct coarse coordinate directions. For any open \(S\) these two occupied children now give neighbors in *distinct auxiliary coordinates*, filling \(S\). After all open parents are occupied, every open child with at least two open parents fills, because the two deletions are again in different coordinates. Thus \(x\) becomes active. This uses only sites in the two displayed layers and is valid for the modified rule. There is no assumption that the auxiliary parent \(S\) itself is open in either neighboring block.

## 2. A high-density, bounded-dependence good field

All open indicators are independent at density \(s\). For fixed \(x,S,y,z\), the candidate events for different \(\ell\notin S\) are independent. In each neighbor the other parents are \((S\setminus\{i\})\cup\{\ell\}\), \(i\in S\), so different \(\ell\)'s use disjoint labels and a child cannot be confused with a parent. The success probability of one candidate is
\[
  \pi=s^3\,\mathbb P\{\operatorname{Bin}(K-1,s)\ge2\}^2\ \ge c s^3 .
\]
Indeed \(4\le (K-1)s\le5\); the zero and one terms of this binomial have sum at most \(e^{-4}+5e^{-3}<1/2\). For large \(m\) and \(K\le m/2\), the chance of fewer than two successes is at most \(C e^{-c'ms^3}\) by the binomial bound. The number of neighbor pairs is a fixed constant, so
\[
 \mathbb P(x\text{ is not good})
 \le C\binom m{K-1}e^{-c' m s^3}
 \le C\exp\!\left(K\log\frac{em}{K-1}-c' m s^3\right).           \tag{2}
\]
For \(s\ge C_0(\log m/m)^{1/4}\) with \(C_0\) a sufficiently large absolute constant, the right side tends to zero uniformly in \(s\). In fact \(K\le6/s\), and \(m s^4\ge C_0^4\log m\), so the negative term dominates the entropy term by a fixed factor. It tends to infinity in magnitude uniformly. In this regime \(K\le m/2\) and \(m s^3\to\infty\), as used above.

The good-site indicators on \(\mathbb Z^3\) have a fixed dependence range, since each only uses its own block and its six adjacent blocks. By [Liggett–Schonmann–Stacey domination](https://doi.org/10.1214/aop/1024404279), they contain a coupled i.i.d. open field of any prescribed density \(1-q_*\) sufficiently close to one, uniformly for large \(d\) in this regime. Construct the coupling on the pollution field alone, with extra independent randomness if needed; it need not be coordinatewise monotone.

## 3. Seeds, arbitrarily small original \(p\), and a specified parent

The original three-state law can be realized by independent open indicators of density \(s\) and independent seed flags of density \(p/s\), with a site initially occupied when it is open and its flag is one. Declare a coarse seed flag if *every* flag in the two-layer block equals one. This has probability
\[
              u=(p/s)^{\binom m{K-1}+\binom mK}>0 ,
\]
independently between blocks and of the complete pollution field and its domination coupling. A flagged block is active initially, since every open site in it is initially occupied.

Run the three-dimensional modified threshold-two model first on the actual good-site field, with the independent flag as its initial seed on good sites. By §1, all coarse sites it eventually occupies become active in the original dynamics. It contains the modified process on the i.i.d. dominated field, with the same independent flags on the latter's open sites. This i.i.d. process has \(q=q_*\), \(p=(1-q_*)u\). Choose \(q_*>0\) so small that the joint limit in Gravner–Holroyd Theorem 1 ensures an eventual occupation probability at least \(1/2\) for every sufficiently small positive \(u\). This is permissible at that fixed \(q_*\): by definition of the two-variable limit, one can take both arguments below a common constant. The same lower bound holds for larger \(u\) by monotonicity, but only \(p\downarrow0\) is needed here.

To obtain occupation of the original origin, use the actual good-site process for the correlation, not the potentially nonmonotone domination coupling. Its event that coarse block \(0\) eventually occupies is increasing in the independent pollution-open indicators and seed flags: the good criterion is increasing and the coarse rule is monotone. The event that the specified parent at the original origin is open is also increasing. By Harris's inequality, both events occur with probability at least \(s/2\), and then that parent is eventually occupied by activation. This proves \(\phi_d(0+,q)\ge s/2\) in the stated regime for the modified rule. The standard dynamics dominates the modified one under the same initial states.

Finally, if \(s<1/(2d-1)\), elementary self-avoiding-path counting shows that every nearest-neighbor open component is almost surely finite. In a finite component, any eventual occupation requires at least one initial seed there; for fixed pollution this probability goes to zero as \(p\downarrow0\). Dominated convergence gives \(\phi_d(0+,q)=0\) for either rule. These two bounds on \(s\) give (1).
