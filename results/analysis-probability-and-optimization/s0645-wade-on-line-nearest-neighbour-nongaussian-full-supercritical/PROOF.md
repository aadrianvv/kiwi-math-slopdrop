# The supercritical online nearest-neighbour limit is never Gaussian

The on-line nearest-neighbour graph connects each new point to its closest predecessor. Andrew Wade [2009, Theorem 2.2 remark (a), p.5 of the manuscript](https://arxiv.org/pdf/math/0702414#page=5) asked whether the centered limit is non-Gaussian in every dimension \(d\ge2\) for \(d/2<\alpha\le d\). Penrose–Wade had treated the one-dimensional law and \(\alpha>d\); existence of the \(L^2\) limit for every \(\alpha>d/2\), Poisson as well as fixed count, is Wade's theorem. The present result proves the remaining non-Gaussian claim, not the distinct critical CLT/variance question at \(\alpha=d/2\).

Let \(X_1,X_2,\ldots\) be independent uniform points of \([0,1]^d\). Write \(r_j=\min_{i<j}|X_j-X_i|\) for \(j\ge2\), \(S_n=\sum_{j=2}^n r_j^\alpha\), and \(\mu_n=\mathbb ES_n\). Let \(Q=Q(d,\alpha)\) be the mean-zero limit of \(S_n-\mu_n\) for \(\alpha>d/2\). Put \(p=\alpha/d\). Then \(Q\) is nondegenerate, and for some \(c,C>0\) and all sufficiently large \(x\),
\[
 \Pr(Q<-x)\ \le\
 \begin{cases}
  C\exp(-c x^{1/(1-p)}), & 1/2<p<1,\\
  C\exp(-\exp(c x)), & p=1,\\
  0, & p>1 .
 \end{cases}                                               \tag{1}
\]
In particular no nondegenerate Gaussian can be this limit. The laws for passage to a Poisson count and for fixed counts coincide as in Wade's theorem. The argument also works for an i.i.d. density bounded below on any fixed convex body of full dimension.

## 1. Deterministic bounded difference after clipping

For any finite ordered configuration, restrict the scored arrivals to a given index interval and replace \(r^\alpha\) by \(\min(r,R)^\alpha\). Changing any one input point changes the total clipped score by at most \(C_{d,\alpha}R^\alpha\), independent of the number of inputs or of \(R\). It is enough to compare insertion of a point \(z\) at its appointed index to the same sequence with that input omitted (delete only its own score, keeping the other index labels). Its own added score is bounded by \(R^\alpha\). To account for later affected scores, cover directions from \(z\) by finitely many cones of angular diameter \(\theta<\pi/3\), assigning directions in overlaps to one cone. In a cone list in time order the scored points \(y_i\) whose clipped score strictly decreases when \(z\) is present. Their new parent is \(z\) and \(r_i=|y_i-z|<R\). If \(y_i\) precedes \(y_{i+1}\) in that cone, \(y_i\) was already a predecessor of \(y_{i+1}\) even without \(z\); hence
\[
  r_{i+1}<|y_i-y_{i+1}| \quad\Longrightarrow\quad
  r_{i+1}<\frac{r_i}{2\cos\theta}.
\]
The right implication is the cosine rule. For the first affected score the old clipped weight is at most \(R^\alpha\); for every later one it is at most \(|y_i-y_{i+1}|^\alpha\le (r_i+r_{i+1})^\alpha\). The geometric series bounds the sum of all decreases in this cone by \(C_\alpha R^\alpha\). Ties without a strict score decrease need not be counted; if a later point coincides with \(z\), there can be no still-later changes once it is inserted. For a first arrival without a predecessor use the usual score zero. If deleting the first point creates a different first arrival, that change costs at most another \(R^\alpha\); all other affected scores are covered by the argument. Comparing two replacements to the same omission proves the bound. The use of cones to control the add-one cost is classical (e.g. Wade Lemma 3.1); the deterministic length clipping with the chronological fallback is what permits the one-sided tail argument.

For the centered clipped difference over arrival indices \(m<j\le 2m\), denote it by \(B_m(R)\). By bounded differences for \(2m\) independent inputs,
\[
 \Pr(B_m(R)<-u)\le \exp\big(-c u^2/(m R^{2\alpha})\big).     \tag{2}
\]
The same concentration bound (on either side) applies for a final index anywhere between \(m\) and \(2m\), so in particular \(\|B_m(R)\|_2\le C m^{1/2}R^\alpha\).

## 2. Only a deterministic mean loss is paid in the left tail

Independently of \(X_j=x\), a ball of radius \(s\) at \(x\) has at least \(c s^d\) sampling mass up to the fixed diameter. This is immediate for the cube. For the stated convex-body extension, a fixed small interior ball homothetically contracted towards \(x\) gives the same uniform lower bound under the density assumption. Hence \(\Pr(r_j>s)\le e^{-c(j-1)s^d}\), and \(\mathbb E r_j^\alpha\le C j^{-p}\). Integration of the same exponential tail gives
\[
  L_m(R):=\sum_{j=m+1}^{2m}\mathbb E(r_j^\alpha-R^\alpha)_+
       \le C m^{1-p} e^{-c m R^d} .                        \tag{3}
\]
Indeed \(v=mt^d\) in the tail integral absorbs the gamma-tail polynomial into a weaker exponential. Clipping is pointwise downward, so
\[
 (S_{2m}-S_m)-\mathbb E(S_{2m}-S_m)\ge B_m(R)-L_m(R).       \tag{4}
\]
In particular we do not condition on uniform covering of the old point cloud, or pay its failure probability.

For completeness, (2)–(3) also prove existence of the \(L^2\) limit directly. Take \(R=m^{-\chi/d}\) with \(1/(2p)<\chi<1\). On each dyadic block the centered clipped statistic has \(L^2\) norm \(O(m^{1/2-\chi p})\), summable over dyadic \(m\). The raw clipping loss is between zero and \(m(\sqrt d)^\alpha\), and (3) bounds its mean exponentially in \(m^{1-\chi}\) times a polynomial, so its \(L^2\) norm and centered \(L^2\) norm are summable too. The same estimates hold uniformly for partial blocks and tend to zero; hence the entire centered sequence converges in \(L^2\).

## 3. Split at a deterministic time and take a dyadic tail

Let \(m\ge2,\ m_k=2^k m\), and choose \(R_k=(A(1+k)/m_k)^{1/d}\) for a fixed sufficiently large \(A\). Formula (3) gives
\[
 \sum_{k\ge0} L_{m_k}(R_k)\le C e^{-c A}m^{1-p},
\]
also for \(p=1\) (where the final factor is 1). The bound remains true if any clipping radius exceeds the diameter, when the corresponding loss is zero. Let \(q=2^{-(2p-1)/4}<1\) and assign allowances \(u_k=x(1-q)q^k/4\). By (2) their bad-event probabilities sum to at most
\[
 C\exp(-c x^2 m^{2p-1})                                    \tag{5}
\]
for \(x^2m^{2p-1}\ge1\): the exponents are proportional to \(x^2 m^{2p-1}2^{(2p-1)k/2}/(1+k)^{2p}\), which dominate a fixed positive multiple of \(x^2 m^{2p-1}2^{(2p-1)k/4}\). No independence between dyadic blocks is required. Off that union, (4) holds simultaneously with the assigned allowances. Summing and taking an almost surely converging dyadic subsequence (available by \(L^2\) convergence) gives
\[
 Q\ge (S_m-\mu_m)-x/4-C e^{-c A}m^{1-p}.
\]
For \(1/2<p<1\), choose \(m=\lfloor(c_0 x)^{1/(1-p)}\rfloor\) with \(c_0\) sufficiently small; \(\mu_m\le C m^{1-p}\) and \(S_m\ge0\). Then the displayed lower bound is greater than \(-x\), and the exponent in (5) is a constant multiple of \(x^{1/(1-p)}\). If \(p=1\), choose \(m=\lfloor e^{c_0 x}\rfloor\) using \(\mu_m\le C(1+\log m)\); (5) has a doubly exponential exponent, giving the second line of (1). For \(p>1\) the means are uniformly bounded, so the support is bounded below.

## 4. Nondegeneracy and Poisson scope

In the same infinite sequence swap the second and third arrivals and leave everything else unchanged. From the fourth arrival onward the predecessor point sets are identical before and after the swap. With positive probability \(X_2,X_3\) are closer to each other than either is to \(X_1\), but their two distances to \(X_1\) are unequal (choose small interior balls about three suitable points on a short line segment). Then the difference in the two early scores is \(|X_2-X_1|^\alpha-|X_3-X_1|^\alpha\ne0\). The mean is invariant under the swap. Letting \(n\to\infty\) in \(L^2\), the two identically distributed limiting variables differ with positive probability, so they cannot be constant. Nondegeneracy and the lighter-than-Gaussian left tail prove the claim.

Finally set \(N_n\sim\mathrm{Poisson}(n)\) independent of the sequence. Then \(S_{N_n}-\mu_{N_n}\to Q\) in \(L^2\) by mixing fixed-count errors, since they are bounded and go to zero at deterministic large counts. Also \(\|\mu_{N_n}-\mu_n\|_2=o(1)\): where \(n/2\le N_n\le2n\) the moment bound gives \(|\mu_{N_n}-\mu_n|\le C n^{-p}|N_n-n|\), and the complementary contribution is exponentially small by Poisson tails and the linear deterministic bound on \(\mu_j\). Therefore \(S_{N_n}-\mathbb E S_{N_n}\) has the same limit and satisfies the same conclusion.