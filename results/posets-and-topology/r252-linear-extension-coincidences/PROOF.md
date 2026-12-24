# Linear-extension coincidences in height two and the equality cases of Stanley and Alexandrov–Fenchel

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r252.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Let $e(P)$ be the number of linear extensions of a finite poset $P$. The **height** is the maximum cardinality of a chain.

**Theorem.** Under deterministic polynomial-time many-one reductions, the following problems are $\mathsf C_{=}\mathsf P$-complete.

1. Given two posets of height two, are their numbers of linear extensions equal?
2. Given a poset of height two and two specified incomparable maximal elements, is either one equally likely to come first among the two in a uniformly random linear extension?
3. Given a poset of height two and two specified minimal elements, are they equally likely to be the first element in a uniformly random linear extension?
4. For each fixed $k\ge2$, does equality hold in the generalized Stanley inequality for a specified element with $k$ other elements pinned to specified positions?

Each decision reduction below produces one comparison instance and preserves its yes/no answer. It is not a parsimonious reduction for computing extension counts.

The first assertion proves the conjecture immediately before Theorem 12.4 of Chan and Pak [1, §12.4], which asks for completeness under Turing reductions. For unrestricted posets and even permutation posets, their earlier result [2, Theorem 1.4] rules out membership in the polynomial hierarchy unless it collapses. The height-two classification needs no assumption on which integers occur as extension counts in height two. The earlier evaluation hardness for this class [4] does not itself give a comparison reduction. We do not preserve the separate permutation-poset restriction in [2]. The fourth assertion proves Chan and Pak's Conjecture 10.1 in [3], which asks for completeness for sufficiently large $k$, and reaches the exact threshold $k=2$ in light of known polynomial-time results for $k\le1$ [3, §1.4]. The last step from relative extension counts to the generalized Stanley inequality uses their reductions [3, Theorem 7.1 and Lemma 4.3].

Section 6 proves completeness for Alexandrov–Fenchel equality on TU-polytopes, even with only three distinct polytopes. It uses a direct coordinate-projection reduction from assertion 3.

The core construction uses neither an oracle for counting extensions nor a reduction from the hardness of computing $e(P)$. It realizes a signed Boolean count by a difference of two order-polytope volumes. Its sign is preserved as well: the corresponding strict comparisons in the first three problems are $\mathsf{PP}$-complete.

## 1. Signed Boolean counts and order volumes

Fix an input to any language in $\mathsf C_{=}\mathsf P$, so membership is $f=g$ for two counts of polynomial-length Boolean witnesses satisfying polynomial-time predicates. Use witnesses of a common length, requiring padding bits to be zero. Construct a bounded fan-in Boolean circuit on a selector bit $s$ and the witness bits, computing the first predicate if $s=0$ and the second if $s=1$. Express the gate conditions by clauses of at most three literals forbidding invalid local assignments, using fan-in at most two and require the output to equal one. The resulting CNF $\Phi$ includes all input bits among its variables, even unused ones. Each accepting input extends uniquely to the internal wires, whence

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \qquad (1)
$$

For a poset $P$ on $N$ elements, assign each element an independent uniform coordinate in $(0,1)$, and impose all order inequalities strictly. The resulting region has volume $e(P)/N!$: the $N!$ coordinate orders have equal volumes and ties have measure zero. It suffices to impose generating relations, as all consequences then hold automatically.

## 2. Boolean tests using only lower-to-upper relations

Every state and every control in the construction consists of two distinct **upper** elements. All such pairs are disjoint. A state pair has two orientations: its indexed coordinates are either increasing or decreasing. A step joins two successive state pairs $u,v$ and reads a bounded set $J$ of upper control elements consisting of whole pairs. The same controls may be read repeatedly. The new elements introduced by a step are all **lower** elements and are distinct from those of every other step.

For a control element with coordinate $r$, put $I_r(t)=[r>t]$. We will use a Boolean test $g(t)$ given by an integer polynomial in these indicators. Reduce powers using $I_r^2=I_r$, and collect coefficients to write

$$
g(t)=\sum_{S\subseteq J} c_S \prod_{r\in S} I_r(t).
$$

Take $M=1+\max_{S\subseteq J}|c_S|$. For each $i,j\in\{0,1\}$ and **every** $S\subseteq J$, including those with $c_S=0$, create

$$
M+(-1)^{i+j} c_S
$$

fresh lower vertices, each below $u_i,v_j$ and every control in $S$. No other comparisons are imposed on these vertices. We use $|J|\le8$ and uniformly bounded coefficients, so a step has bounded size.

Fix the upper coordinates and integrate out the new lower ones. The resulting factor is

$$
T(u,v)=\prod_{i,j=0}^1\prod_{S\subseteq J}
\min(\{u_i,v_j\}\cup\{r:r\in S\})^{M+(-1)^{i+j}c_S}.
$$

Write $Ru$ for the reversed ordering. Then $T(Ru,Rv)=T(u,v)$ and $T(Ru,v)=T(u,Rv)$. For the moment take the state representatives $u,v$ in increasing order and put

$$
A=T(u,v),\qquad B=T(u,Rv),\qquad \Delta=A-B.
$$

There are two crucial identities. First, $AB$ is the product above with every exponent replaced by $2M$, by reindexing $j$ in the second factor. Since **all subsets** are used, $AB$ is invariant under every permutation of the control coordinates within $J$, in particular under reversal of any control pair. Second, setting $D_u(t)=I_{u_0}(t)-I_{u_1}(t)$, we have

$$
\log(A/B)=2\int_0^1 D_u(t)D_v(t)\,g(t)\,\frac{dt}{t}. \qquad (2)
$$

Indeed, $\log z=\int_0^1([z>t]-1)\,dt/t$ for $0<z<1$. Subtraction cancels the constant terms after summing over $i,j$, and the remaining alternating sum factors as indicated. Here $D_uD_v$ is the indicator of the intersection of the two open intervals between the state coordinates, up to endpoints.

In particular $\Delta$ has the sign of the integral and vanishes exactly when the integral does. Its magnitude is determined by $AB$ and the absolute value of (2), since

$$
A-B=2\sqrt{AB}\sinh\!\left(\tfrac12\log(A/B)\right).
$$

This separation of sign and magnitude is essential for the cancellation below.

## 3. The path of tests

Use one upper control pair $(b,c)$ as two boundary coordinates, and one pair $X=(X_0,X_1)$ for every Boolean variable, including the selector. We also use $X$ for the pair of its numerical values. Write $B_0=I_b$, $B_1=I_c$ and $Y_i=I_{X_i}$ for the current variable. Use one step for each test in the following list:

* **Two tests per variable:**
  $$
  B_0 B_1 (Y_0-Y_1),\qquad (1-B_0)(1-B_1)(Y_0-Y_1).
  $$
* **One test per clause $C$:**
  $$
  (B_0-B_1)^2\left(1-\prod_{\ell\in C}(1-Y_{\ell})\right),
  $$
  where $Y_{\ell}=I_{X_1}$ for a positive literal and $I_{X_0}$ for its negation, with the appropriate variable pair.
* **One selector test:**
  $$
  (B_0-B_1)^2(Y_0-Y_1)
  $$
  for the selector pair.

In each step take $J$ to contain both boundary elements and both elements of each involved variable pair. Repeated occurrences of a variable use the same pair; the reduction to multilinear form in Section 2 handles repeated literals.

Place the steps in a path on fresh upper state pairs $U^0,\ldots,U^m$, one between each consecutive pair. Add one further lower element below the second vertex $U^m_1$ of the final state only. This completes $P$. The construction has polynomial size, as it uses one step per clause, two per variable and one selector step. It has height two: every comparison goes from a lower element to an upper element. The two vertices of $U^0$ are incomparable and maximal.

Fix numerical values in increasing order for the two coordinates of each state, and for now fix labeled control coordinates. For the two possible orientations of each successive state pair, the step matrix is

$$
\begin{pmatrix}A&B\\B&A\end{pmatrix}.
$$

Summing over the orientations of intermediate states is matrix multiplication. The last extra lower vertex, when integrated out, gives final weights $(U^{m,+},U^{m,-})$, where $+$ and $-$ denote the larger and smaller numerical values. Therefore the difference of the two initial orientations is

$$
(1,-1)\left(\prod_{\text{steps}}
\begin{pmatrix}A&B\\B&A\end{pmatrix}\right)
\binom{U^{m,+}}{U^{m,-}}
=(U^{m,+}-U^{m,-})\prod_{\text{steps}}\Delta. \qquad (3)
$$

There are no other conditions on state orientations.

## 4. Exact conditional cancellation

Fix $b,c$ and fix the two numerical values in **each** state and variable pair in increasing order. Ignore ties, a null set. Integrating over sorted values and summing over all labelings gives the original integral: each relabeling has Jacobian one. Let $l=\min(b,c)$ and $h=\max(b,c)$.

For the first test of a variable $X$, the function $g$ is $\mathrm{sgn}(X_0-X_1)$ on $(X^-,X^+)\cap(0,l)$ and zero elsewhere, up to endpoints. For the second test replace $(0,l)$ by $(h,1)$. By (2), a failed overlap with the two relevant state intervals kills the product in (3) for **every** labeling. Otherwise both tests have the same sign, their magnitudes are unchanged by reversal of $X$, and

$$
X^-<l<h<X^+.
$$

Assume these tests pass for all variables. Then throughout the common interval $(l,h)$ each variable has exactly one indicator equal to one. Declare a variable true precisely when $X_1=X^+$. Its two indicators on this interval are exactly the truth values of its two literals.

The clause test is now zero everywhere for an unsatisfied clause, making $A=B$. For a satisfied clause it is **exactly** the indicator of $(l,h)$, independently of which or how many literals satisfy it. Its contribution $\Delta$ is nonnegative, and is positive whenever both state intervals and $(l,h)$ have a common point. Its magnitude for every satisfying assignment is the same: (2) is then the same and $AB$ is invariant under all variable reversals. In particular no assignment-dependent density remains from any clause. The selector test is the indicator of $(l,h)$ multiplied by $(-1)^{\sigma(s)}$, giving that sign and a common magnitude.

Consequently, after summing over the two labelings of each variable pair, (3) is exactly

$$
W\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=W(f-g)
$$

for a nonnegative weight $W$ depending only on the fixed numerical data. Explicitly, $W$ uses the common magnitudes in (3), taking the clause and selector integrals as if the test were $[l<t<h]$, and is zero if any required overlap fails. This definition also applies if there are no satisfying assignments.

The weight has positive integral. For example take $b,c$ near $0.4,0.6$, every sorted variable pair near $(0.2,0.8)$ and every sorted state pair near $(0.1,0.9)$. Every required overlap then contains an open interval and the terminal factor in (3) is positive. All these conditions persist on a set of positive measure. For boundedness, on the passed-variable region choose separately for each clause a labeling that satisfies that clause. This is possible because the construction uses no empty clauses. Its common magnitude is then the absolute difference of two products in $[0,1]$, hence at most one. This does not require a labeling satisfying all clauses simultaneously; the other factors are likewise bounded by one. If no assignment satisfies the formula the difference is identically zero.

Let $E_0,E_1$ be the counts of linear extensions of $P$ in which $U^0_0$ precedes $U^0_1$, or vice versa. We have proved $E_0-E_1=c(f-g)$ with $c>0$ (choose any positive $c$ in the unsatisfiable case). This proves the claimed balance hardness.

For the minimal-element variant, add to $P$ two new lower vertices $z_0,z_1$ below $U^0_0,U^0_1$, respectively, with no other relations, forming $Q$. In the difference of the volumes for $Q-z_0$ and $Q-z_1$, integrating out the one surviving new vertex gives initial weight $U^0_1-U^0_0$. Thus the row $(1,-1)$ in (3) is multiplied by the positive difference between the larger and smaller initial values. We conclude

$$
e(Q-z_0)-e(Q-z_1)=c'(f-g),\qquad c'>0. \qquad (4)
$$

Both posets still have height two and the same number of elements. They even differ, after identifying their single surviving new vertices, only in the upper neighbor of that vertex. This proves assertion 1. The two counts are exactly the numbers of extensions of $Q$ beginning with $z_0$ and $z_1$, proving assertion 3 and, equivalently, completeness of comparing $e(Q)/e(Q-z_i)$ for two minimal elements of the **same** poset.

## 5. The generalized Stanley inequality

For a distinguished element $x$, let $N(a)$ count extensions with $x$ at position $a$ and with $k$ other specified elements at specified positions. The equality question is

$$
N(a)^2=N(a-1)N(a+1).
$$

For clarity we give the two final many-one transformations of Chan and Pak [3, Theorem 7.1 and Lemma 4.3] in the special case needed here.

Let $n=|Q|$. Form the series sum of a copy of $(Q-z_0)^*$, a new single element $r$, and a disjoint copy of $Q-z_1$, where $*$ denotes order duality. Add one more element $w$: put a left element below $w$ if its original lies above $z_0$ in $Q$, and put $w$ below a right element if its original lies above $z_1$ in $Q$. The two possible positions of $r$ in this poset are $n,n+1$. When $w$ is after $r$, it plays the role of $z_1$ in the right copy; when before $r$, it plays the role of $z_0$ in the dual left copy. The respective extension counts at positions $n,n+1$ are

$$
A=e(Q-z_0)e(Q),\qquad B=e(Q)e(Q-z_1).
$$

Add a disjoint three-element chain $a<b<c$ and pin $a,c$ to positions $n,n+4$. The central element $b$ can be inserted at any of $n+1,n+2,n+3$. The counts for $r$ at those three positions are therefore $2A,A+B,2B$, respectively. The generalized Stanley defect is

$$
(A+B)^2-4AB=(A-B)^2.
$$

By (4) this vanishes exactly when $f=g$. For larger fixed $k$, append $k-2$ top elements in a chain above everything and pin them in their forced positions. All three counts remain unchanged. This proves assertion 4.

All four problems are in $\mathsf C_{=}\mathsf P$: an extension is a polynomially checkable permutation, and products are counted by pairs of witnesses. For strict comparison in the first three problems use the characterization of $\mathsf{PP}$ by $f>g$ and the positive multipliers of Section 4. $\square$

The almost-completeness conjecture for the set of numbers of extensions of height-two posets [2, Conjecture 5.17] remains a separate question.

## 6. Alexandrov–Fenchel equality with three distinct polytopes

In the terminology of [3, §§1.1, 3.8], a TU-polytope is a nonempty bounded polytope given by inequalities $Ax\le b$, where $A$ is totally unimodular and $b$ is integral. Lower-dimensional polytopes are allowed. The ambient dimension is part of the input and polytopes are given explicitly by their inequalities. Use the normalization in [3, (2.1)], so that $V(P,\ldots,P)=\mathrm{vol}_d(P)$ in ambient dimension $d$. We write $R[j]$ for $j$ repeated arguments.

**Theorem.** Testing equality in the Alexandrov–Fenchel inequality for TU-polytopes is $\mathsf C_{=}\mathsf P$-complete under polynomial-time many-one reductions. Hardness holds already for three distinct polytopes, in the form

$$
V(K,L,R[d-2])^2=V(K,K,R[d-2])\,V(L,L,R[d-2]),
$$

where $K,L$ are coordinate unit squares and $R$ is a height-two poset's order polytope embedded in a coordinate hyperplane. This answers the three-polytope question of Chan and Pak [3, §10.8].

**Hardness.** Use the poset $Q$ and its minimal elements $z_0,z_1$ from (4). Put $n=|Q|$, $d=n+1$, and let $O\subset\mathbb R^n$ be the order polytope of $Q$: coordinates range from zero to one and $x_p\le x_q$ for $p\le_Q q$. Write $S_i=[0,e_{z_i}]$ for the unit coordinate segment in the direction of $z_i$. Set

$$
R=O\times\{0\},\qquad K=S_0\times[0,1],\qquad L=S_1\times[0,1].
$$

These have polynomial-size TU descriptions. Indeed the order inequalities form a transposed directed incidence matrix and all remaining rows are signed coordinate vectors.

Let $a_i$ be the $(n-1)$-volume of the projection of $O$ forgetting $z_i$. This projection is exactly the order polytope of $Q-z_i$, since any admissible coordinates there extend by putting $x_{z_i}=0$. Thus $a_i=e(Q-z_i)/(n-1)!$.

For positive $r,s,t$ we have

$$
\mathrm{vol}_d(rR+sK+tL)
=(s+t)\mathrm{vol}_n(rO+sS_0+tS_1).
$$

The coefficient of $r^{n-1}$ in the last $n$-volume is $s a_0+t a_1$: it is linear in $s,t$ by homogeneity, and adding a coordinate segment increases the volume by its length times the corresponding projected volume, by slicing each fiber. Therefore the coefficient of $r^{n-1}$ on the left is $(s+t)(s a_0+t a_1)$. The multinomial factors for $st,s^2,t^2$ are $d(d-1),d(d-1)/2,d(d-1)/2$, respectively. Consequently the three mixed volumes, in their displayed order, are

$$
\frac{a_0+a_1}{d(d-1)},\qquad
\frac{2a_0}{d(d-1)},\qquad
\frac{2a_1}{d(d-1)} .
$$

Equality holds if and only if $a_0=a_1$, as desired.

**Membership.** For any $d$ input TU-polytopes $P_1,\ldots,P_d$ in $\mathbb R^d$, all vertices are integral by Cramer's rule. Write $P_S=\sum_{i\in S}P_i$, with $P_\varnothing=\{0\}$. By the multivariate Ehrhart theorem [5, Theorem 2.3 and §2],

$$
d!\,V(P_1,\ldots,P_d)
=\sum_{S\subseteq[d]}(-1)^{d-|S|}|P_S\cap\mathbb Z^d|. \qquad (5)
$$

Indeed $|\mathbb Z^d\cap\sum_i t_iP_i|$ is polynomial for nonnegative integer $t_i$, of total degree at most $d$. Its homogeneous part of degree $d$ is the ambient volume polynomial, by ordinary Ehrhart theory along integer rays; both vanish in that degree if the sum has dimension below $d$. The alternating sum selects precisely the coefficient of $t_1\cdots t_d$.

The right side of (5) belongs to $\mathsf{GapP}$, the class of differences of two $\#\mathsf P$ functions. Count pairs $(S,y)$ with $y\in\mathbb Z^d\cap P_S$ according to the indicated sign. Every vertex coordinate of a summand has absolute value at most $d\max(1,\|b\|_\infty)$ by the cofactor formula, so all candidate points have polynomial-bit unique encodings in a common bounding box. Membership of $y$ in $P_S$ is deterministic polynomial time by rational linear programming: ask for **real** $x_i\in P_i$ with $\sum_{i\in S}x_i=y$. Decompositions are not counted. Validity of the TU descriptions, including nonemptiness and boundedness, can likewise be checked in polynomial time [3, §3.8].

Since $\mathsf{GapP}$ is closed under products and differences, multiplying the Alexandrov–Fenchel defect by $(d!)^2$ gives a $\mathsf{GapP}$ function. Its zero test belongs to $\mathsf C_{=}\mathsf P$. If invalid descriptions are declared no-instances, set the gap to one on them. The proof allows rational right sides as well if a common positive integer denominator is first cleared by dilating every polytope by that factor. No membership conclusion for arbitrary rational constraint matrices is needed. $\square$

## Replay

The accompanying [script](checks/verify.py) checks the conditional transfer identities on eleven small formulas, including repeated literals and contradictory clauses. It constructs multiplicities by Boolean Möbius inversion, evaluates all four raw matrix entries and checks their ratio by an independent product over coordinate gaps. It also checks the two deleted-vertex weights, signs and cancellation. The replay uses integer and rational arithmetic throughout; it checks the integrand, not a full enumeration of extensions. See [replay details and output](checks/REPLAY.md); these tests are supplementary.

## References

1. S. H. Chan and I. Pak, [*Linear extensions of finite posets*, §12.4, p. 36](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf#page=36).
2. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint](https://arxiv.org/abs/2308.10214).
3. S. H. Chan and I. Pak, [*Equality cases of the Alexandrov–Fenchel inequality are not in the polynomial hierarchy*](https://doi.org/10.1017/fmp.2024.20), Forum of Mathematics, Pi **12** (2024), e21. [Conjecture 10.1, p. 32](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S2050508624000209#page=32).
4. S. Dittmer and I. Pak, [*Counting linear extensions of restricted posets*](https://arxiv.org/abs/1802.06312), Electronic Journal of Combinatorics **27** (2020), P4.48.
5. C. Haase, M. Juhnke-Kubitzke, R. Sanyal and T. Theobald, [*Mixed Ehrhart polynomials*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i1p10), Electronic Journal of Combinatorics **24** (2017), P1.10. [Theorem 2.3](https://www.math.uni-frankfurt.de/~theobald/publications/mixedehrhart3.pdf#page=3).
