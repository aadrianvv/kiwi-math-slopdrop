> **ID:** `Wave 3.7` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2018
> **Target / Source:** [McAllister–Rochais, Electron. J. Combin. 25(1), P1.64](https://doi.org/10.37236/6059)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/REPLAY.md`](checks/REPLAY.md); sanity-only) · ✅ Lean 4 fully verifies the ranked result
> **Supporting Proofs:** [`supporting/07e-ehrhart-convex-grafting-lemma.md`](supporting/07e-ehrhart-convex-grafting-lemma.md), [`supporting/07f-ehrhart-all-periods-dimension-three.md`](supporting/07f-ehrhart-all-periods-dimension-three.md)
> **Scope & Prior-Work Credit:** McAllister–Rochais (2018) pose the period-sequence question for convex rational polytopes; Beck–Sam–Woods (2008) give divisor chains, McAllister–Moriarity (2015) cover dimension two, McAllister–Rochais give convex $`(1,p,1,\dots,1)`$, and McAllister (arXiv:2002.03257) gives arbitrary sequences only for nonconvex polytopal balls and convex $`(p_0,p_1,1,\dots,1)`$. Claim: every $`(p_0,\dots,p_{d-1},1)`$ is the period sequence of a full-dimensional convex rational $`d`$-polytope.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Lean 4:** [`wave3_7_ranked_closure`](../../../formalization/KiwiLean/Wave3_7Closure.lean) proves that for every positive dimension and every tuple of positive lower periods, a full-dimensional convex rational polytope has exactly those minimal Ehrhart coefficient periods and a positive constant leading coefficient. The actual `dilatedLattice` count identity holds at every positive integer dilation. The [strict 37-module cold replay](../../../formalization/replays/check-wave3-7-cold.sh) passed with 97 allowed-axiom reports; see the [exact scope](../../../formalization/WAVE3-7-SCOPE.md).
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-3-7.md)

---

# Every period sequence is realized by a convex rational polytope

Private proof draft | 5 December 2026 | Full Round 3 target #7

## Statement

**Setup and notation.** A *rational polytope* is the convex hull of finitely many points of $`\mathbb Q^d`$ (convex unless said otherwise); it is full-dimensional if it has nonempty interior. By Ehrhart's theorem $`|kP\cap\mathbb Z^d|=\sum_{i=0}^{d}c_i(k)k^i`$ for integers $`k\ge1`$, with periodic coefficient functions $`c_i:\mathbb Z\to\mathbb Q`$. The *period sequence* of $`P`$ is $`(p_0,\dots,p_d)`$, where $`p_i`$ is the minimum period of $`c_i`$. For full-dimensional $`P`$, $`c_d=\mathrm{vol}(P)`$ is constant, so $`p_d=1`$. Throughout, "modulo polynomials" means modulo ordinary polynomials in $`k`$ (all of whose coefficients have period 1), and a function $`f:\mathbb Z\to\mathbb Q`$ is *$`p`$-periodic* if $`f(k+p)=f(k)`$.

**Source question.** [McAllister–Rochais, *Periods of Ehrhart coefficients of rational polytopes*, Electron. J. Combin. 25(1) (2018), #P1.64](https://doi.org/10.37236/6059), §1 (p. 2): for a convex rational polytope (their standing convention, footnote 1 on p. 1, with nonconvex polytopal balls treated separately), "Our question is thus: What are the possible period sequences of rational polytopes?" They realize $`(1,p,1,\dots,1)`$ convexly (their Theorem 1.3) and $`(1,\dots,1,p,1)`$ nonconvexly for $`3\le n\le11`$ or $`n=13`$ (Theorem 1.4); Beck–Sam–Woods realize sequences with $`p_{d-1}\mid\cdots\mid p_0`$. [McAllister, arXiv:2002.03257](https://arxiv.org/abs/2002.03257) realizes every $`(p_0,\dots,p_{n-1},1)`$ by a *not-necessarily-convex* polytopal ball (his Theorem 1.2) and $`(p_0,p_1,1,\dots,1)`$ convexly (his Theorem 1.1). [McAllister and Moriarity, Theorem 1.4](https://arxiv.org/abs/1509.03680) already give the convex result in dimension two. The question left open concerns the full range of dimensions.

**Theorem.** For every d≥1 and every tuple of positive integers (p_0,…,p_(d−1),1), there is a full-dimensional convex rational d-polytope whose Ehrhart coefficient functions have exactly those minimum periods. The final 1 is necessary because the leading coefficient is the volume. This answers the convex period-sequence question of [McAllister–Rochais](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i1p64) in draft; the earlier [arbitrary-sequence construction](https://arxiv.org/abs/2002.03257) did not require convexity. This is not a classification of Ehrhart quasi-polynomials themselves. No priority claim or independent refereeing.

We use the convex grafting lemma proved in 07e (restated with its proof in the Appendix below), which adds strict caps at lattice vertex neighborhoods, with only polynomial contributions from the removed integral corners and connectors. A separate local cut below produces the penultimate period; no previously constructed isolated-period polytope is needed. For d=1 the segment [0,1/p_0] suffices. Below d≥2.

## 1. Divisor-averaged functions and their pivot

For p≥2, call a p-periodic function invariant if it depends only on gcd(k,p). These rational-valued functions have the basis 1_{s|k}, s|p (including the constant for s=1). If its value at gcd(k,p)=p/q is A(q), the coefficient of 1_{p|k} is

```math
beta_p = \sum_{q|p} \mu(q) A(q).
```

This is ordinary Möbius inversion of A(q)=sum_(s|p/q) beta_s. Averaging an arbitrary p-periodic f(rk) over r=0,…,p−1 gives such a function; at k of order q its value is the average of f over the q equally spaced residues.

The Bernoulli polynomial multiplication identity gives the mean of B_l(x) at x=0,1/q,…,(q−1)/q as q^(−l) B_l(0). Consequently for l≥1 its averaged pivot is

```math
B_l(0)\,\prod_{\substack{s\mid p\\ s\text{ prime}}}(1-s^{-l}).
```

For even l≥2 this is nonzero, and for odd l>1 it vanishes. The identity follows by summing the exponential generating function; the nonvanishing of even Bernoulli numbers is the classical Euler formula for zeta(2j).

## 2. Two rational-apex strict caps with opposite averaged pivots

Fix a dimension D≥2, put n=D−1, and take P=pU with U a positive integer to be chosen large. Consider two pyramids over the standard unimodular n-simplex in the base plane y=0, with apex straight over its origin vertex, at rational heights 1/P and (P−1)/P. Write T_+ and T_− for those two pyramids; explicitly, in coordinates $`(x,y)\in\mathbb R^n\times\mathbb R`$,

```math
T_+=\{x\ge0,\ y\ge0,\ \textstyle\sum_i x_i+Py\le1\},\qquad T_-=\{x\ge0,\ y\ge0,\ (P-1)\sum_i x_i+Py\le P-1\}.
```

Each has exactly one nonintegral vertex and a strict inward direction at its lattice base facet. All tangent rays at that apex pass through lattice base vertices.

First analyze them before dilation by U. For the height 1/P pyramid,

```math
\mathrm{Ehr}_{T_+}(k) = \sum_{h=0}^{\lfloor k/P\rfloor} \binom{k-Ph+n}{n}.
```

This comes from integer-height slicing. With u={k/P}, the contribution of the monomial L_F(t)=t^j in the base Ehrhart polynomial to the degree-zero periodic part is, modulo a constant,

```math
-P^j B_{j+1}(u)/(j+1).
```

Faulhaber's Bernoulli difference gives this directly; its other term is an ordinary polynomial in k. In particular there are no positive-degree nonconstant parts.

For the other height, count instead by s, the sum of the n nonnegative coordinates in the base. For 0≤s≤k there are binom(s+n−1,n−1) choices of those coordinates, and the number of heights is floor(a(k−s)/P)+1 for a=1 or a=P−1. The sum of the two height counts is k−s+1+1_{P|(k−s)}. Hence the sum of the two pyramid Ehrhart functions, modulo polynomials, is the function

```math
\sum_{h=0}^{\lfloor k/P\rfloor} \binom{k-Ph+n-1}{n-1}.
```

For example one can read this directly by taking the terms with k−s a multiple of P. The same Bernoulli formula now uses the standard (n−1)-simplex base polynomial, also without positive-degree periodic parts.

Dilate both pyramids by U. Then their residue argument u becomes {k/p}, with Bernoulli amplitudes still powers of P, since the functions in question are degree zero. Form the p-residue average. Let j be the largest odd positive integer not exceeding n. Section 1 shows that the leading power in P of the averaged p-pivot of the positive-height 1/P pyramid comes from the coefficient of t^j in binom(t+n,n), with common nonzero factor −B_(j+1)(0)/(j+1) times product_(s|p)(1−s^(−j−1)). Higher even j give zero after averaging. If n is odd, the impulse sum for T_++T_− has base degree n−1, so does not contribute at that leading power. If n is even, j=n−1, and the impulse sum has leading coefficient 1/(n−1)! while binom(t+n,n) has coefficient (n+1)/(2(n−1)!) at that degree. The former is strictly smaller because n≥2. In both cases the leading P^j pivot of T_− has sign opposite that of T_+. Choosing integer U sufficiently large makes the two nonzero pivots opposite. We denote the dilated caps Q_+, Q_−. Their apex denominator is p; their only periodic coefficient is constant-degree.

## 3. Raise the relevant coefficient while keeping a strict cap

For each i with 0≤i≤d−2, use the caps just constructed with D=d−i. Add i independent wedge coordinates:

```math
W = \bigl\{(x,t_1,\ldots,t_i) : x\in Q,\; 0\le t_j \le H_j + b_j n_{\mathrm{base}}(x)\ \text{for all } j\bigr\}.
```

Here n_base is an integral normal to the base plane, zero on it, positive in the strict inward direction of the cap. (Sign convention, made explicit in the verification campaign: "strict inward direction" is the common strict recession direction $`u`$ of the nonbase facets required by the grafting lemma of the Appendix; for $`Q_\pm`$ it is $`u=(0,\dots,0,-1)`$, pointing from the apex through the base, which after grafting points into the host polytope. Thus $`n_{\mathrm{base}}=-y`$, the fibre bound $`H_j-b_jy`$ decreases towards the apex, and $`C_j=H_j-b_jy(v)`$.) Take b_j positive multiples of p. Choose positive integers H_j sufficiently large that the fibers have positive length, and write C_j=H_j+b_j n_base(v)>0 at the rational vertex v. The resulting d-dimensional cap has lattice base F×prod_j[0,H_j]. It opens strictly along an inward base direction u with the added coordinates between 0 and b_j n_base(u). All inequalities not defining the base become strictly more permissive in that direction.

At dilation k, a point x∈kQ∩Z^D contributes prod_j(H_j k+1+b_j n_base(x)). We now justify the periodic degree calculation for this weighted count. Write x=kv+(x−kv) around the sole nonintegral vertex. At any lattice vertex, its cone contribution in [Brion's generating-function identity](https://arxiv.org/abs/math/0506466), with such a polynomial weight in k and x, is polynomial in k, by translating by k times that vertex and taking a fixed Laurent constant term. At v, the cone is simplicial; write r_1,…,r_D for primitive edge rays. Relative to the apex kv its enumerator is

```math
F_k(\xi) = \frac{N_k(\xi)}{\prod_h \bigl(1-\exp(\langle \xi, r_h\rangle)\bigr)}.
```

The numerator enumerates the representatives in the semi-open ray parallelepiped of the shifted lattice Z^D−kv. It depends only on k mod p. Moreover for any h, kv differs from an integral point by a multiple of r_h, since that edge contains a lattice base vertex. Translation along r_h and reduction modulo its integer ray vector therefore pairs the representatives of the shifted lattice with those at residue zero, agreeing in all coordinates other than r_h. Thus N_k−N_0 vanishes on the hyperplane <xi,r_h>=0 for each h. In the independent ray coordinates it is divisible as an analytic germ by all those coordinates simultaneously, and F_k−F_0 is analytic at xi=0.

(Precision added in the verification campaign. The pairing: if $`w=v+\tau r_h`$ is the lattice base vertex on the edge, then $`\mathbb Z^D-kv=\mathbb Z^D+k\tau r_h`$, and $`x\mapsto x-k\tau r_h`$ followed by reduction modulo the ray lattice $`\bigoplus_i\mathbb Z r_i`$ changes only the $`r_h`$-coordinate of a parallelepiped representative; on $`\langle\xi,r_h\rangle=0`$ the exponential $`e^{\langle\xi,x\rangle}`$ does not see that coordinate. The weighted count is $`\phi(\partial_\xi)`$ applied to Brion's identity, where $`\phi`$ is the polynomial weight; each vertex term is meromorphic with poles on the hyperplanes $`\langle\xi,r\rangle=0`$ of its edges, while the total is entire. "Value at $`\xi=0`$" therefore means: restrict to a generic line $`\xi=s\eta`$ with $`\langle\eta,r\rangle\ne0`$ for every edge direction $`r`$ of $`Q`$, and take the constant term of the Laurent expansion in $`s`$ for each vertex term; these constant terms sum to the count. An analytic germ restricts to an analytic function of $`s`$, and the constant term of $`e^{s\langle\eta,kv\rangle}F_0(s\eta)`$ is a polynomial in $`k`$ of degree at most the pole order, so all assertions below hold after this specialisation.)

This analytic difference contains all the contributions that depend on the dilation residue: the fixed reference F_0, even when multiplied by exp(<xi,kv>), only yields an ordinary polynomial in k. Centered moments in n_base(x−kv) of the analytic difference are its derivatives at zero and hence are periodic of degree zero; the centered weight cancels differentiation of the exponential translation factor. Therefore expand the fiber product as prod_j(C_j k+1+b_j n_base(x−kv)). The degree-i periodic term is exactly prod_j C_j times the degree-zero perturbation of Q, and there is no nonconstant coefficient above i. All other periodic terms have degrees at most i−1. This proves the wedge assertion including signs. For i=0 no wedges are needed.

## 4. Realize literal residue averages with positive integral copies

For a fixed wedge and p, we can form a finite package of copies of integer dilations Mk of its Ehrhart function such that every nonconstant coefficient of the package is a positive common multiple (depending on degree) of its average over all arguments rk mod p. This uses only addition. Namely choose, for every residue r, i+1 distinct positive integers M_(r,j)≡r mod p near Tj for j=1,…,i+1. Normalize the nodes by T. Choose rational weights w_(r,j) so that the moments of degrees 0,…,i of the nodes M_(r,j)/T equal the corresponding moments of the nodes j with weights all 1. By Vandermonde inversion, these weights are rational, and tend to 1 as T→∞, hence are positive for sufficiently large T. Clearing all denominators at once gives integral multiplicities, with the same sums of weights times M^a for every r and for each a≤i. A dilation contributes M^a c_a(Mk) in degree a. When we sum it over the package, its nonconstant part is the stated multiple of the average. Integer dilations preserve strict opening and the integral base, so every member of this package is a valid graft. This also applies for i=0 (one node per residue).

We have therefore constructed, for every p≥2 and every 0≤i≤d−2, two packages of actual convex strict caps: no coefficient above degree i is nonconstant; all nonconstant coefficient functions are invariant and p-periodic; and the pivot beta_p of degree i has opposite nonzero signs in the two packages. Lower-period terms in the same coefficient can be present.

## 5. Produce the penultimate period by cutting smooth lattice corners

A smooth lattice corner is a lattice vertex whose inward tangent cone has a basis of primitive integer rays of determinant ±1. Begin with a lattice polytope having arbitrarily many such corners. For instance, start with a cube and repeatedly truncate one smooth corner by the integer equation x_1+…+x_d=H in coordinates of its unimodular cone. Dilate the lattice polytope sufficiently far before each such cut so it is local. For a positive integral H the d new vertices are lattice points, and at each new vertex the old coordinate normals except one together with the sum normal have determinant ±1. Each cut grows the number of smooth lattice vertices by at least d−1.

Let p=p_(d−1). If p=1 we do not need any penultimate cut. Otherwise at disjoint smooth lattice corners cut the local simplex x_1+…+x_d<M/p, keeping the boundary face, for positive integers M chosen below. At dilation k the removed count is

```math
D_p(Mk) = \binom{\lceil Mk/p \rceil+d-1}{d}.
```

This follows by counting nonnegative integer solutions with sum strictly less than Mk/p. For M=1 the degree-(d−1) periodic part of D_p, modulo constants, is

```math
\frac{p^{-d+1}}{(d-1)!}\, g(\{k/p\}),\qquad g(0)=0\text{ and }g(u)=1-u\text{ for }0<u<1.
```

All periods divide p, as the residue-wise expression is polynomial. Use the same positive integer phase-matching argument of §4, now matching moments through d−1 (the leading degree d of the cut count has constant coefficient), to make every nonconstant coefficient of the entire cut package invariant. For the penultimate coefficient, the residue average of g at order q is (q−1)/(2q), so its p-pivot is −(1/2)prod_(prime s|p)(1−1/s), which is nonzero. The removed count is subtracted; its sign changes but its nonzero p-pivot does not vanish. Because all periods divide p, the least period of this coefficient is exactly p. Indeed the only divisor-basis term with nonzero Fourier coefficient at a primitive p-th root is 1_{p|k}, so a nonzero p-pivot forces least period p.

## 6. Solve the triangular prescription and realize it geometrically

Work with periodic coefficients modulo ordinary constants. Let L be the least common multiple of all desired periods. Treat the signed contribution of the penultimate cut package as fixed. For i=d−2,d−3,…,0, prescribe 1_{p_i|k} if p_i>1 or zero if p_i=1. The lower-degree effects of all packages already chosen (including the penultimate cuts) are invariant of period dividing L. In degree i, process divisors s>1 of L in decreasing order. Use the sign-appropriate cap package of period s to set the coefficient of 1_{s|k} to the desired rational value, with a nonnegative rational multiplier; such a package changes only this pivot and terms at proper divisors in degree i, and no coefficient above it. Continue to completion. The linear calculation is rational. Multiply the entire package list, including the penultimate cuts, by a common denominator; this scales each intended nonconstant coefficient by the same positive integer while preserving its least period, and all target zeros remain zero. No cap package changes the penultimate coefficient.

Finally perform all finitely many local operations with no rescaling between them. Choose a smooth lattice starting polytope with enough distinct vertices as above and assign one to each local operation. In 07e the orientation, translation and integer cut height for each graft can be chosen from its local tangent cone, independent of the final dilation. The rational cuts at the other assigned corners also have fixed offsets. Take one sufficiently large starting dilation so that all chosen truncated corner neighborhoods are local and pairwise disjoint. Each graft changes the polytope only in its own truncated corner neighborhood, and its addition lies within the original dilated polytope; each direct cut also just removes its own corner. Thus all other local cones remain unchanged and each visibility proof still applies. By 07e and the exact local cut counts, the final convex polytope has the periodic part of the signed cut package plus the sum of the integer cap list. This establishes all desired minimum periods simultaneously.

(Detail added in the verification campaign. Let $`P_0`$ be the dilated smooth starting polytope. The Appendix lemma is applied to the *current* polytope $`P_{\mathrm{cur}}`$ at a still untouched vertex $`v`$; it needs only that $`P_{\mathrm{cur}}\subseteq P_0`$ and that $`P_{\mathrm{cur}}\cap\{n_v\le H_v\}=D_v\cap\{n_v\le H_v\}`$, where $`D_v`$ is the tangent cone and $`n_v,H_v`$ are the local data of that graft. Both persist: a graft at $`v'`$ produces $`K`$ with $`K\cap\{n_{v'}\ge H_{v'}\}=P_{\mathrm{cur}}\cap\{n_{v'}\ge H_{v'}\}`$ and $`K\subseteq P_{\mathrm{cur}}\cup S_-(v')\subseteq P_0`$, and a cut only removes a neighbourhood of its own corner; for one large starting dilation all truncated corner neighbourhoods $`S_-(v)`$ and cut simplices are pairwise disjoint. Hence the Ehrhart function of the final polytope is, modulo polynomials, $`\mathrm{Ehr}_{P_0}`$ plus the sum of the graft contributions minus the sum of the cut counts; $`\mathrm{Ehr}_{P_0}`$ is a polynomial. In the final polytope, $`c_{d-1}`$ is a polynomial constant plus the cut-package contribution, which has least period exactly $`p_{d-1}`$ by §5, and for $`i\le d-2`$, $`c_i`$ equals a constant plus a positive integer multiple of $`1_{p_i\mid k}`$ (or a constant if $`p_i=1`$), whose least period is $`p_i`$.)

## Appendix. The convex grafting lemma (from [`supporting/07e-ehrhart-convex-grafting-lemma.md`](supporting/07e-ehrhart-convex-grafting-lemma.md))

**Lemma.** Let $`P`$ be a full-dimensional convex rational $`d`$-polytope with an integral vertex $`v`$, $`d\ge2`$. Let $`Q`$ be a full-dimensional convex rational $`d`$-polytope with an integral facet $`F`$ such that the remaining facet inequalities $`a_i(x)\le b_i`$ of $`Q`$ admit a common strict recession direction $`u`$ ($`a_i(u)<0`$ for all nonbase facets). Then for every sufficiently large integer $`T`$ there is a convex rational $`d`$-polytope $`K\subseteq TP`$, differing from $`TP`$ only in a bounded neighbourhood of $`Tv`$ that depends on $`Q`$ and the tangent cone of $`P`$ at $`v`$ but not on $`T`$, with

```math
\mathrm{Ehr}_K(k)\equiv\mathrm{Ehr}_P(Tk)+\mathrm{Ehr}_Q(k)\pmod{\text{polynomials in }k}.
```

*Proof.* Translate $`Tv`$ to $`0`$ by a lattice vector and let $`D`$ be the inward tangent cone of $`P`$ at $`v`$ (pointed, full-dimensional). After a lattice translation, the base $`F`$ of $`Q`$ lies in $`\{n=0\}`$ and $`Q\subseteq\{n\le0\}`$ for a primitive integral form $`n`$. Let $`C=\{u:a_i(u)<0\ \forall i\}`$ (open, nonempty). Then $`n>0`$ on $`C`$: otherwise a ray from a point of $`Q`$ in a direction $`u\in C`$ with $`n(u)\le0`$ stays in $`Q`$, contradicting boundedness.

*Fitting the cap into the cone.* Choose an integral $`f`$ in the interior of the dual cone of $`D`$, a primitive lattice vector $`w\in\ker f`$, a primitive lattice vector $`u\in C`$ and $`A\in GL_d(\mathbb Z)`$ with $`Au=w`$. For large $`N`$ the map $`B=I+N\,w f`$ ($`\det B=1`$ since $`f(w)=0`$) sends every extreme ray $`e`$ of $`D`$ to $`e+Nf(e)w\in AC`$, because $`f(e)>0`$ and $`w`$ is interior to the open cone $`AC`$. Replace $`Q`$ by $`B^{-1}AQ`$; now $`D\setminus\{0\}\subseteq C`$, and lattice counts are unchanged. Translate by a lattice vector $`t`$ deep inside $`D`$ so that the result $`Q'`$ (with base $`F'`$ in $`\{n=n(t)\}`$) lies in $`D`$.

*Truncation.* The section $`D\cap\{n=1\}`$ is compact and every nonbase functional of $`Q'`$ is negative on it, so for $`H>n(t)`$ large every point of $`D\cap\{n\ge H\}`$ satisfies all nonbase inequalities of $`Q'`$. Choose $`H`$ divisible by $`n(e)`$ for every primitive extreme ray generator $`e`$ of $`D`$; then $`S_-=D\cap\{n\le H\}`$ is a lattice polytope with lattice facet $`S=D\cap\{n=H\}`$. For $`T`$ large, $`TP\cap\{n\le H\}=S_-`$ (the other facets of $`P`$ have slack at $`v`$ growing linearly in $`T`$); in particular $`Q'\subseteq TP`$.

*The graft.* Put $`P_+=TP\cap\{n\ge H\}`$, $`K=\mathrm{conv}(P_+\cup Q')`$ and $`M=\mathrm{conv}(F'\cup S)`$ (a lattice polytope). Then (i) $`K\cap\{n\ge H\}=P_+`$, since $`K\subseteq TP`$; (ii) $`K\cap\{n\le n(t)\}=Q'`$, since $`P_+`$ and $`Q'`$ satisfy all nonbase inequalities of $`Q'`$; (iii) $`K\cap\{n(t)\le n\le H\}=M`$, since a segment from $`Q'`$ to $`P_+`$ crosses $`\{n=n(t)\}`$ in $`K\cap\{n=n(t)\}=F'`$ and $`\{n=H\}`$ in $`S`$. So $`K=Q'\cup M\cup P_+`$ with $`Q'\cap M=F'`$, $`M\cap P_+=S`$, $`Q'\cap P_+=\varnothing`$, and $`TP=P_+\cup S_-`$ with $`P_+\cap S_-=S`$. These decompositions are dilation-equivariant, so inclusion–exclusion gives, for all $`k\ge1`$,

```math
\mathrm{Ehr}_K=\mathrm{Ehr}_{TP}+\mathrm{Ehr}_{Q'}+\mathrm{Ehr}_M-\mathrm{Ehr}_{S_-}-\mathrm{Ehr}_{F'},
```

and $`M,S_-,F'`$ are lattice polytopes, $`\mathrm{Ehr}_{Q'}=\mathrm{Ehr}_Q`$. $`K`$ is convex and rational, $`K\subseteq TP`$, and $`K`$ differs from $`TP`$ only inside $`S_-`$. $`\square`$

In §6 the lemma is used with $`TP`$ replaced by the current polytope, which agrees with $`D\cap\{n\le H\}`$ near $`v`$ as explained there; the proof above uses nothing else about $`TP`$.

## Prior work and what is new

- [McAllister–Rochais (2018)](https://doi.org/10.37236/6059): the question; convex $`(1,p,1,\dots,1)`$ (Thm 1.3); nonconvex $`(1,\dots,1,p,1)`$ in some dimensions (Thm 1.4); the pentagon/heptagon gadgets.
- Beck–Sam–Woods, *Maximal periods of (Ehrhart) quasi-polynomials*, J. Combin. Theory Ser. A 115 (2008): sequences with $`p_{d-1}\mid\cdots\mid p_0`$, in particular convex $`(p,1,\dots,1)`$.
- [McAllister, arXiv:2002.03257](https://arxiv.org/abs/2002.03257): arbitrary $`(p_0,\dots,p_{n-1},1)`$ for not-necessarily-convex polytopal balls (Thm 1.2) and convex $`(p_0,p_1,1,\dots,1)`$ (Thm 1.1).
- Standard tools: Möbius inversion, the Bernoulli multiplication theorem and Faulhaber's formula; Brion's theorem ([Beck–Haase–Sottile, arXiv:math/0506466](https://arxiv.org/abs/math/0506466) for the form used); McMullen's theory of rational polytopes for background.
- What is new: the convex case for arbitrary sequences. The new ingredients are the grafting lemma (Appendix), the opposite-sign rational-apex caps (§2), the wedge lift that moves a degree-zero periodic perturbation to degree $`i`$ without creating higher periodic terms (§3), the moment-matched packages (§4), the smooth-corner cut for the penultimate coefficient (§5) and the triangular solve (§6).
- Searches (December 2026 campaign): arXiv API title/abstract queries "period sequence" + Ehrhart, "period collapse", Ehrhart quasi-polynomial + period + convex; web searches for the McAllister–Rochais question and for papers citing McAllister (2020). No convex realization of arbitrary period sequences was found (negative search result, not a priority certificate).

- Zenodo record (added in the verification campaign, 11 December 2026): the same theorem is stated in Z. He, *Every Ehrhart coefficient-period sequence has a convex realisation*, Zenodo [10.5281/zenodo.25038504](https://doi.org/10.5281/zenodo.25038504) (record created 10 December 2026, after this collection's public release), Theorem 1: for every $`n\ge1`$ and all positive $`p_0,\dots,p_{n-1}`$ there is a full-dimensional convex rational polytope in $`\mathbb R^n`$ with period sequence $`(p_0,\dots,p_{n-1},1)`$. The record builds one piece per nontrivial period from a lattice-preserving shear, a rational shadow and coordinate segments, and glues the pieces by a convex unimodular placement; it also gives a separate closed-form family with an isolated penultimate period (its Theorem 2). Specific to this entry is the route: the opposite-sign rational-apex caps, the wedge lift, the moment-matched packages, the smooth-corner cut and the grafting lemma.

## Reproducibility

The proof uses no computation. `SANITY-ONLY` checks in [`checks/`](checks/) (commands, runtimes and expected output in [`checks/REPLAY.md`](checks/REPLAY.md)) recompute, by exact lattice-point counting, the cap pivots of §2 ($`D\le4`$), the wedge claim of §3, the cut count of §5 ($`d\le4`$), and run the whole construction end to end in the plane for six target sequences, counting the lattice points of the final convex polygon by brute force.
