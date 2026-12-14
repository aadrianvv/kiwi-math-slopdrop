# The exponential spectrum below the tree bound, and a Mathieu gap above two

Research draft. Proposed proof conditional on the proposed manuscripts [Gap](GAP.md), [Tower](TOWER.md) §§2–4 and [Unary](UNARY.md) §§2–4 and their dependencies. We use finite frames and supported lifts, not the theorem on reduct counts.

## 1. Statements

For an oligomorphic permutation group $H$ on a countably infinite set, let $f_H(n)$ count its orbits on unordered $n$-element subsets. Equivalently these are the unlabelled profiles of countably infinite $\omega$-categorical structures, using their full automorphism groups. Let $\beta=2.483\ldots$ be the growth constant of the unlabelled non-plane rooted full binary trees by leaves, and put $q=1/\beta$ as in Gap §1.

Call an action **small** if there is no polynomial $p$ with
$$
 f_H(n)\ge \beta^n/p(n)\qquad(n\ge1).
 \tag{1}
$$

**Theorem A.** For every small action the limit $\rho=\lim f_H(n)^{1/n}$ exists, is strictly below $\beta$, and $f_H(n)\ge \rho^n/p(n)$ for some polynomial $p$ at all positive $n$. In particular smallness is equivalent to $\liminf f_H(n)^{1/n}<\beta$. The following list gives **exactly** all possible values of $\rho$ below $\beta$.

For a permutation group $J$ on a nonempty set define the alphabet series
$$
 A_J(z)=\sum_{r\ge1} f_J(r) z^r
$$
with zero coefficients above the degree for a finite set. Write $\lambda(A)$ for the reciprocal of the positive solution of $A(z)=1$ in the cases below.

* Take $\lambda(A_J)$ for all permutation groups on finite nonempty sets for which $A_J(q)<1$.
* Use also $\lambda(A)$ for the following four infinite alphabets:
$$
 \frac z{1-z},\qquad
 \frac{1}{(1-z)(1-z^2)}-1,\qquad
 A_{\operatorname{Aut}(S(2))}(z),\qquad
 A_{\operatorname{Aut}^{\pm}(S(2))}(z).
 \tag{2}
$$
Here $S(2)$ is the countable dense local order and the sign permits simultaneous edge reversal. The first two series come from the pure countable set and a countable perfect matching. In particular $2$ is included.

**Theorem B.** The least possible root limit (also the least possible lower exponential rate $\liminf f_H(n)^{1/n}$) strictly larger than $2$ is
$$
 \lambda_*=\lambda\left(z+z^2+\cdots+z^{12}+z^6\right)
          =2.01494\ldots .
$$
It is attained by rationally ordered fibres carrying the Mathieu group $M_{12}$. More precisely every oligomorphic action has either a root limit at most two, or $f_H(n)\ge \lambda_*^n/p(n)$ at all positive $n$ for a polynomial $p$.

The only accumulation points of the rates in Theorem A are
$$
 2,\qquad \lambda\left(\frac{1}{(1-z)(1-z^2)}-1\right)=2.48119\ldots .
$$
In §7 we reduce the entire finite-group part of the spectrum to a finite list specified using groups of degree at most $255$, and three elementary infinite sequences of polynomials. The finite list need not be expanded for the conclusions above.

This addresses the initial range of [Braunfeld, *Monadic stability and growth rates of $\omega$-categorical structures*, Problem 3](https://arxiv.org/pdf/1910.04380v3#page=12), about classifying the structures and describing the exponential growth spectrum. For the question of the next gap see [Bodor, SSAOS 2023, final slide](https://www.math.sk/ssaos2023/slides/Talk_Bodor_Bertalan.pdf#page=56). [Bodor, *Structures with not too fast unlabelled growth*](https://arxiv.org/pdf/2507.16985), notably §§5 and 7, already obtains the generalized Fibonacci rates below two and the associated classification. We do not claim the spectrum below two as new. The gap here is above two for **arbitrary** oligomorphic groups; the primitive gap with endpoint $\beta$ is different. We do not determine rates above the tree bound.

## 2. Lifting a tower of blocks

We may close up $H$ without changing finite tuple orbits. Throughout this section $H$ is fixed, closed and small on a countably infinite set $D$. We use the facts in Gap §2 on smallness under naming finite parameters, taking invariant parts and quotients and passing to finite-index subgroups. Brackets indicate a supported action: $H[E]$ consists of permutations on $E$ belonging to $H$ when extended by identity off $E$.

We build successive $H$-invariant partitions of $D$, starting with singleton blocks. Denote the current block set by $X$ and write $D_x$ for the block at $x\in X$. The invariant we maintain is that
$$
 K_x=H[D_x]\quad\text{has finite index in}\quad
 R_x=H_{\{D_x\}}|_{D_x} .
 \tag{3}
$$
Here braces mean the setwise stabilizer. Notice that $K_x$ is closed and normal in $R_x$, so $R_x$ is closed as well. Each is oligomorphic and, on infinite sets, small: the stabilizer fixing a representative of the block is already oligomorphic and small, and (3) suffices for the supported group. The product of the $K_x$ over arbitrary lists of different blocks is available by closedness.

As in Unary §5 form frames over $X$. In each block orbit take a reference block $D_{x_0}$. A frame above $x$ is an identification $D_{x_0}\to D_x$ by an actual $H$-transport, modulo precomposition by $K_{x_0}$. There are $[R_x:K_x]$ of these, transported by $H$. Write $Z$ for the set of all frames, with its projection to $X$. Transport on one frame at $x$ determines transport on them all: two restrictions giving the same transport there differ precisely by precomposition by a member of $K_x$. Conversely actual restrictions that differ in this way agree on all frames at $x$.

The image $F$ of $H$ on $Z$ is closed. Given a limit permutation, for each block choose a transport realizing its action there on all the finitely many frames. Combine the transports. For finitely many blocks at a time, one simultaneous approximant agrees on their frames; correct independently on those blocks by the $K_x$. This realizes the combined permutation on arbitrary finite lists of points, proving membership in $H$. Consequently the image $G$ on $X$ is also closed by the finite-fibre projection observation of Unary §2, and is small when $X$ is infinite. The action $F$ is a closed finite cover of $G$, with kernel of the map $H\to F$ equal to $\prod_x K_x$.

If $X$ is finite, stop. Otherwise apply Tower §3 to $G$ on $X$, obtaining an invariant partition into blocks $B\subset X$, some nonsingleton, and supported groups $L_B$ transported by $G$. These are trivial on finite blocks. The infinite possibilities are
$$
 \operatorname{Sym}(B),\quad
 \text{oriented linear or circular order groups with one or two dense colours},
 \quad \operatorname{Aut}(S(2)).
$$
Colours in these groups are named. The new blocks in $D$ are $E_B=\bigcup_{x\in B}D_x$.

Let $Z_B$ denote the frames over $B$. By Unary §3 applied to $F$,
$$
 S_B=\{s\in F[Z_B]:s\text{ induces a member of }L_B\}
$$
projects onto $L_B$ and has finite index in $F_{\{Z_B\}}|_{Z_B}$. **This application is to the finite frame fibres, not to the possibly infinite $D_x$.**

The preimage of $S_B$ under frame transport on $H_{\{E_B\}}|_{E_B}$ is exactly
$$
 J_B=\{h\in H[E_B]:h\text{ induces a member of }L_B\}.
$$
Indeed a transport whose frame action belongs to $S_B$ can first be lifted on $D$ with identity on frames outside $Z_B$. Correct inside the indicated blocks by the $K_x$ to give the desired restrictions, and cancel every action outside $E_B$ using the same independent corrections there. The converse is immediate. Thus $J_B$ projects onto $S_B$, and has finite index in $H_{\{E_B\}}|_{E_B}$. In particular (3) holds at the new level. The number of ordered pair orbits including the diagonal strictly decreases on the base at each reduction, since some off-diagonal pair and a diagonal pair project to the same pair. Hence the process stops at a finite partition.

## 3. The rate comparison at one infinite node

Take an infinite $B$ as above. On the frames over any single $x\in B$, $S_B$ has **trivial single-fibre supported group**. In fact a motion supported on just those frames lifts to a motion of $H$ which, after independent corrections on all other blocks, is supported on $D_x$. Such a motion is in $K_x$ and fixes those frames too.

It follows that the kernel of $S_B\to L_B$ is finite. Here is the argument of Unary §3 specialized to this situation. In $L_B$ use a rational order subgroup $T$ with one or two dense colours as in Tower §4 (cutting open in the circular cases). Number the finite frame sets so that $T$ lifts to $S_B$ by preserving the numbers, by Tower §2. If $k$ belongs to the kernel, its coordinate permutations $k_x,k_y$ at two positions of the same colour agree. Indeed commute $k$ with a number-preserving lift moving $x$ to $y$ inside a bounded interval, then conjugate by lifts fixing $y$ and squeezing that interval towards $y$. The limit is supported just above $y$ with permutation $k_x k_y^{-1}$ or its inverse, hence trivial. Thus just one coordinate per colour determines $k$.

There is a subgroup $P_B$ of $S_B$ with the following description.

* For a linear order take the full base group, and for a circle or the local order first fix one base point $a$. The resulting action off $a$ in the latter cases is a rational linear order with one or two dense colours: for the local order take the half-circle from the selected lift of $a$, using the choice of selected lift for the other points as a bit. In each case choose a lift of this whole linear order group preserving frame numbers by finite-label lifting. Its image $P_B$ is finite index in $S_B$, or in the stabilizer of $a$ in $S_B$ when $a$ was named, by the finite kernel.
* For $\operatorname{Sym}(B)$ fix a frame over one point $a$. The kernel just considered, constant in the one-colour numbering, acts freely on that frame set because transport on one frame determines transport on the whole set. Thus the frame stabilizer projects injectively and with closed finite-index image onto the group on $B\setminus\{a\}$. It projects onto the full symmetric group there, and is topologically isomorphic to it, as in Unary §4: the projection is closed by finiteness of frame fibres and the infinite symmetric group has no proper closed finite-index subgroup. A further point stabilizer fixes all frames above that point since another infinite symmetric group has no continuous finite quotient. Thus frames may be numbered equivariantly (transport a numbering from one point), and this frame stabilizer serves as $P_B$. It has finite index in the stabilizer of $a$.

In either case take the inverse image $J'_B$ of $P_B$ in $J_B$. This is finite index in $H[E_B]$ or in its stabilizer of $a$ when $a$ was named. It follows that, writing $u(n)=f_{H[E_B]}(n)$,
$$
 u(n)\le f_{J'_B}(n)\le C(n+1)u(n+1).
 \tag{4}
$$
Indeed naming a position can be achieved by naming one real element of $D_a$ and then forgetting that element. Mark this element in the union with an $n$-set, using monotonicity of $u$ as in Gap §2. Finite-index passage costs just a constant.

In these frames $J'_B$ acts by the **full** base motions specified above and independent child groups $K_x$. To see this, in each orbit of the remaining positions choose identifications from one reference child using representatives of the first frames. Concretely the map from one child to another is the composite of the second identification with the inverse of the first. Every base motion lifts with these exact identifications, since its lift preserves the chosen frames and we can correct independently on each child by $K_x$. Conversely any other local change with the same frame transport belongs to $K_x$. At a named position the action is just $K_a$. Thus no uncounted frame twists can distinguish separate copies of a word or multiset.

## 4. The counting rules

At each child put $a_r=f_{K_x}(r)$ and $A_x(z)=\sum_{r\ge1}a_r z^r$. Take the value one for the empty set. The child series is constant on a base orbit. We compute from the bottom up, proving existence of the root limits for infinite blocks and polynomial-denominator lower bounds at the same time.

**Finite nodes.** For a finite list of children the independent product has series $\prod_x(1+A_x)$. It has finite index in the supported group on the union: the permutations of the finite list and the frame actions on its finitely many frame sets have finite image and the kernel is the independent product. This applies at the final partition as well. If the union is infinite, the rate is the maximum of the infinite child rates, with the lower bound inherited by using just one child and losing a constant. For the upper bound use convergence of the product strictly inside the smallest radius.

**Symmetric nodes.** By §3 the series for $J'_B$ is
$$
 (1+A_a(z))\prod_{r\ge1}(1-z^r)^{-a_r},
 \tag{5}
$$
where $a_r$ is the common child profile, including at $a$. Indeed the unnamed occupied positions give multisets of nonempty child types. The rate is the child rate if the children are infinite and one otherwise. For the upper bound the product converges at every $0<z<1$ strictly inside the child radius: use $-\log(1-z^r)\le z^r/(1-z)$. For the lower bound use just one occupied child in the infinite case, and existence of subsets of every size otherwise. By (4) a polynomial-denominator lower bound $c\alpha^n/(n+1)^b$ for $J'_B$ gives one for $H[E_B]$, with exponent at most $b+1$, adjusting constants and shifting the argument by one.

**Ordered nodes.** In all remaining infinite cases, after the possible naming of $a$ let
$$
 A(z)=\sum_i A_{x_i}(z)
$$
with one representative $x_i$ for each dense colour of the resulting linear order. The series for $J'_B$ is
$$
 \frac{C(z)}{1-A(z)},\qquad
 C(z)=
 \begin{cases}
  1+A_a(z)&\text{if a point was named},\\
  1&\text{otherwise}.
 \end{cases}
 \tag{6}
$$
Indeed the occupied positions off that point give arbitrary words of nonempty child types, tagged by the base colours. Every such word occurs by density, and matching words is sufficient by order extension and §3. A named child has the same series as a remaining one: in the circle case its colour recurs densely, and for the local order the original group is transitive.

Necessarily $A(q)\le1$. Otherwise already a finite truncation gives an exponential base larger than $\beta$ by the composition recurrence in Gap §2, impossible by (4) and smallness. Section 5 shows that each of the admissible $A$ has a positive root $R$ of $A(R)=1$, strictly inside the disk of analyticity of both $A$ and $C$. The root is unique on $|z|\le R$: equality in the triangle inequality and the strictly positive linear coefficient force $z=R$. It is simple. Subtract
$$
 \frac{C(R)}{R A'(R)}\frac1{1-z/R}
$$
from (6) to get a function analytic in a larger disk, by isolatedness of zeros. Hence the coefficients are asymptotic to a positive constant times $R^{-n}$. In particular equality $A(q)=1$ is impossible by (4) and smallness. This node gives rate $\lambda(A)<\beta$ with the required lower bound.

## 5. Which infinite alphabets are possible?

First, two dense colours are possible only for finite singleton children or for a singleton and a two-point transitive child. Indeed the linear coefficient cannot be at least three. Both colours must thus have transitive children. Two nonsingletons would give $2q+2q^2>1$, and one child of size at least three would give $2q+q^2+q^3>1$, using $q>161/400$ from Gap. Hence $A=2z$ or $2z+z^2$. The first gives rate two, and the second is also the finite alphabet for a trivial action on two points.

Consider a single dense colour with an infinite child and write $J$ for its supported group. It is closed, oligomorphic and small by (3). Put $a_r=f_J(r)$. As in Gap §4, $A_J(q)\le1$ forces $a_1=1$. If $a_2=1$, then $J$ is primitive and by Gap it is highly homogeneous or one of the two local-order groups. These give the first or the last two series in (2).

Otherwise the numerical and pair-colour argument of Gap Lemma 3 applies. For clarity, $a_2=a_3=2$ by monotonicity and the bound at $q$. Make an infinite Ramsey-homogeneous set independent by the choice of which of the two pair orbits counts as edges. There is a mixed triple, so there is no triangle. If all degrees are one we have a perfect matching; otherwise a triple has two edges, so no triple has just one, giving the complete bipartite graph with two infinite classes by transitivity. In both cases $a_r\ge1+\lfloor r/2\rfloor$, and equality holds through size six by the inequality in Gap Lemma 3. We verify that equality holds at **all** sizes, now allowing finitary permutations.

* For a matching, the induced group on pairs of matched points (as blocks) is closed by finite fibres, small and homogeneous on up to six blocks by transversals. Thus it is highly homogeneous by Gap: it is primitive and neither local order is homogeneous on triples. If the kernel is proper in the group of all flips, the annihilator argument of Gap §5 gives only constant flips. The remainder of that section, from the relative-flip homomorphism onwards, then gives the same contradiction on transversals of six blocks in the order cases and of three blocks in the symmetric case. No absence of finitary permutations is used after assuming the kernel proper. Thus all independent flips are present.

  We also need arbitrary **mixed** sets of full pairs and single representatives to be conjugate given the two counts. A highly homogeneous block action alone would not suffice. Here it is necessarily symmetric. In fact on any three blocks the setwise stabilizer is transitive on the three choices of one distinguished block, by taking the union of a full pair and two singleton representatives and using $a_4=3$. This excludes both linear order groups, where the middle is distinguished. On four blocks take two full pairs and two singleton representatives. All choices of the two distinguished blocks are conjugate by $a_6=4$. This excludes both circular order groups, which distinguish adjacent from opposite pairs. Cameron's classification now gives the full symmetric action, proving sufficiency of the counts.
* For two infinite classes, pass to the index-two subgroup preserving them individually. Fix one or two points in the second class setwise. Its projection on the first class, closed up, is small and homogeneous on four-sets by adjoining those one or two points, since the two class sizes in the resulting set are unequal and equality holds through size six. It is therefore highly homogeneous by Gap. Apply the final argument of Gap §6, starting with pointwise stabilizers: the two-point case gives a common single-point closure, and endless indiscernible triviality gives a highly homogeneous subgroup on the first class supported there. The required monadic NIP follows from smallness for the index-two subgroup. Interchange the classes to get the same conclusion there. These independent actions together with exchange make the unordered class counts sufficient.

Thus the remaining infinite alphabet is exactly the second in (2).

All the polynomial alphabets clearly have the required positive solution. The first two infinite series have radius one and diverge there. For the two local-order series, the half-circle word description of [Min §5](MINIMUM.md) gives binary words extended antiperiodically, modulo shifts for the unsigned group and shifts and reversal for the signed group. There are thus between $2^r/(4r)$ and $2^r$ types; the series have radius $1/2$ and diverge there. In all cases this proves the analyticity assertions used in §4.

### Realization

All four infinite series in (2) have value strictly below one at $q$. For the first two substitute $q<0.403$ from Gap §1. For the local orders it suffices to bound the unsigned series. For length $r$ the shift count is
$$
 \frac1{2r}\sum_{\substack{k\mid r\\ k\ \mathrm{odd}}}\varphi(k)\,2^{r/k}.
$$
Indeed for a shift $s$ modulo $2r$, let $d=\gcd(r,s)$. The $d$ cycles modulo $r$ have consistent antiperiodic lifts precisely when $s/d$ is even; for $k=r/d$ this allows $\varphi(k)$ such shifts if $k$ is odd and none otherwise. Each consistent cycle gives one free bit. At $t=0.403$ the series is therefore bounded by
$$
 -\tfrac12\log(1-2t)
   +\frac{t^3}{(1-t^2)(1-2t^3)}<1,
$$
by summing first over $r/k$ and bounding $\varphi(k)\le k$ for odd $k\ge3$.

For each listed alphabet take a densely rationally ordered family of copies of its group, with full independent child actions and all increasing base automorphisms. Use the corresponding finite action, infinite symmetric or matching action, or local-order action as appropriate. These wreath actions are oligomorphic and have series $1/(1-A)$ by the word calculation. Their rates are as listed, and hence they are small. The recursion in §§2–5 proves the converse and all assertions of Theorem A. $\square$

## 6. The first rate above two

Write
$$
 F_r(z)=\sum_{j=1}^{2r}z^j+z^r .
$$
For $0<z<1/2$ these decrease strictly with $r\ge1$, since
$$
 F_r(z)-F_{r+1}(z)=z^r(1-z-z^{r+1}-z^{r+2})>0 .
$$
Consider a finite group in the list of Theorem A. If it has just one orbit at every subset size in its degree, then its rate is below two. Otherwise let $r$ be the first size with more than one orbit. The degree is at least $2r$ by taking complements. Necessarily $r\le6$: if $r>6$ the group is transitive on six-sets, hence six-transitive by [Livingstone–Wagner, Theorem 2(b), Math. Z. 90 (1965), 393–403](https://scispace.com/pdf/transitivity-of-finite-permutation-groups-on-unordered-3ee510vsqy.pdf#page=1). By the classification of finite multiply transitive groups it contains the alternating group (see [Cameron, p. 14](https://cameroncounts.github.io/web/talks/17/sjt_l1.pdf#page=14)), a contradiction. This step uses the finite simple group classification.

Hence $A_J(z)\ge F_r(z)\ge F_6(z)$ on this interval. The same holds for the three infinite alphabets of rate above two, by $r=2$ or $3$. Since $F_6(1/2)>1$, this proves the lower bound on rates. Moreover $F_6(q)<1$ by direct substitution of $0.403$ for $q$, and the twelve-point action of $M_{12}$ has exactly this alphabet: one orbit in each size except six, where the two orbits have sizes 132 and 792 (see [*Decoding the Mathieu group*, §2.3](https://www.math.mun.ca/rbailey00/papers/m12.pdf#page=3)). Theorem A proves attainment. The stronger growth dichotomy of Theorem B follows by including actions satisfying (1).

## 7. Finite alphabets and accumulation

For $d,m\ge1$ write
$$
 P_d(z)=z+\cdots+z^d,\qquad
 Q_m(z)=\sum_{\substack{i,j\ge0\\1\le i+j\le m}} z^{i+2j}.
$$
Besides the finite-group test of Theorem A in degrees through $255$, it suffices to take
$$
 P_d \quad(d\ge256),\qquad Q_m,\quad Q_m+z^m \quad(m\ge128).
 \tag{7}
$$
The bounds on degrees are only for convenience.

**A finite group estimate.** For $s\ge128$, a permutation group $D$ transitive on unordered pairs of an $s$-set with $A_D(q)<1$ contains $\operatorname{Alt}(s)$. Indeed
$$
 |D|\ \ge\ \frac{(1+q)^s}{1+A_D(q)}
  \ >\ \frac{(1.4)^s}{2}
  \ >\ s^{1+\log_2 s},
$$
by bounding each set orbit by the group order. The final inequality holds at $128$ and persists by comparing logarithmic derivatives. Apply [Maróti, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf#page=2). Pair homogeneity implies primitivity; in the product-action exception of that theorem there can be just one coordinate, by the invariant number of differing coordinates. And the action on $k$-sets of an underlying set must be natural or its complement version, by the invariant intersection size of two different $k$-sets. The Mathieu exceptions are outside this degree range. This proves the estimate.

Let $J$ have degree $d\ge256$ and $A_J(q)<1$. Put $a_r=f_J(r)$, $t=161/400<q$. It is transitive by $2t+t^2+t^3>1$. If $a_2=1$, the estimate gives $P_d$. Otherwise $a_2=a_3=2$: the $a_r$ are nondecreasing through $r=4$ by [Livingstone–Wagner, Theorem 1](https://scispace.com/pdf/transitivity-of-finite-permutation-groups-on-unordered-3ee510vsqy.pdf#page=1), and
$$
 t+3(t^2+t^3)>1,\qquad t+2t^2+3(t^3+t^4)>1.
$$
The same pair-colour argument as in §5, using a monochromatic triangle by finite Ramsey, gives a matching or two classes of equal size. Write $d=2m$. In either case the natural subset distinctions give coefficientwise $A_J\ge Q_m$. For the matching count $i$ singleton choices and $j$ full pairs; for two classes take the two counts to be $j,i+j$. In fact all these coefficients are attained exactly through size six since $Q_8(t)+t^6>1$ and $Q_m\ge Q_8$.

### Two equal classes

The index-two class-preserving subgroup projects on either class to a pair-homogeneous group $D$ with $A_D\le A_J$ coefficientwise, by considering subsets contained in that class. Thus both projections contain $\operatorname{Alt}(m)$. The independent kernels on the two sides are normal in the respective projections and are exchanged by conjugation. If nontrivial, both contain the respective alternating group by simplicity and the normal subgroup structure of the symmetric group. This gives profile $Q_m$, since alternating groups suffice to move any one subset of a given size.

If instead both kernels were trivial, the action would be the graph of an isomorphism between the projections. Fix a point on the second side. The resulting projection on the first side is pair homogeneous by considering the union of two first-side points with the fixed point: any two such three-sets are conjugate, and the distinct class counts force the fixed point to match itself. The group on the first side now has order between $(m-1)!/2$ and $(m-1)!$, since the action on the second side was transitive and both projections were faithful. This is impossible: the lower bound exceeds $m^{1+\log_2 m}$ (already use the last $m/2$ factors for even $m$, or $\lfloor m/2\rfloor$ for odd $m$), so the same Maróti argument forces order at least $m!/2$.

### Perfect matching

The block action on the $m$ pairs contains $\operatorname{Alt}(m)$ by the estimate: it is pair homogeneous and its alphabet is bounded by $A_J$, by sets taking one representative in each indicated block. Number the two points in each block by $0,1$. Its flip kernel $W\le\mathbb F_2^m$ is invariant under the alternating group. If it contains a nonconstant vector it contains a vector of weight two by subtracting the image under a 3-cycle, and so contains the even-weight space.

Suppose on the contrary that $W$ consists only of constants or zero. Let $J^*$ be the inverse image of the alternating group. For two blocks fixed individually by an element of $J^*$, the relative flip, i.e. the sum modulo two of the two flips, is identically zero on that stabilizer. Indeed it factors through $\operatorname{Alt}(m-2)$, which has no quotient of order two. On the four choices of lifts of an ordered pair of distinct blocks there are thus at least two orbits under its block stabilizer. Without assuming the diagonal flip is present, define a bit on ordered lifted pairs by transporting the parity of the lifts from one reference ordered block pair by $J^*$. It is well defined by vanishing of the relative flip; it toggles on changing one lift. We only use the resulting **two bit classes**, not transitivity within them.

These classes are preserved or exchanged globally by $J$: the transported bit after applying any element of $J$ has the same toggle property and is $J^*$-invariant by normality, so differs by a constant on all ordered block pairs by transitivity of $\operatorname{Alt}(m)$. Likewise reversing an ordered pair either always preserves or always toggles the bit. In the former case, an unordered triple on distinct blocks has either constant or mixed edge bits, a $J$-invariant distinction. Both occur by changing a lift: from a constant triple flip any vertex, or from a mixed triple flip the common endpoint of the two equal edges. In the latter case the bit defines a tournament on each transversal, with cyclic versus transitive triples distinguished even under reversal. Changing a lift again gives both possibilities. Either case contradicts equality of the size-three coefficient with that of $Q_m$. This excludes a constant kernel.

With all even flips present, every occupancy pattern is matched by the alternating action on blocks (at least one of the three occupancy sizes repeats, permitting parity adjustment). The lifts can be corrected arbitrarily by even flips whenever there is a block of occupancy zero or two. On the transversals occupying every block there are at most two orbits, by parity. Consequently the only possible polynomials are $Q_m$ and $Q_m+z^m$.

### Limits and realization

Both possibilities occur, using the full matching group or the even flip subgroup semidirect with the full symmetric group on blocks, in the chosen numbering. Of course $P_d$ comes from the full symmetric group. They all pass the test at $q$: $Q_m$ increases to
$$
 Q_\infty(z)=\frac1{(1-z)(1-z^2)}-1 ,
$$
and even $Q_m(q)+q^m\le Q_\infty(0.403)+0.403^{128}<1$ for the indicated $m$.

The reciprocals arising from $P_d$ increase strictly to $2$, and those from $Q_m$ increase strictly to $\lambda(Q_\infty)$. The $Q_m+z^m$ rates also tend to $\lambda(Q_\infty)$, by uniform convergence near the positive root. This proves the assertion on accumulation, since there are only finitely many other polynomials and just the four infinite alphabets. The decimal prefixes in Theorem B may be checked by substituting the adjacent endpoints $2.01494,2.01495$ and $2.48119,2.48120$ into the corresponding equations in the rate. $\square$
