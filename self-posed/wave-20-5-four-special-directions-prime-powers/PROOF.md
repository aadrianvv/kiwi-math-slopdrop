> **ID:** `Wave 20.5` · **Category:** Self-Posed Follow-Up
> **Field:** Discrete geometry and tilings · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/2609.20495)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check_four_special_char5_rank2.py`](checks/check_four_special_char5_rank2.py), [`checks/check_four_special_prime.py`](checks/check_four_special_prime.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Wang (Sep 2026 v2, prime-field classification) and Adriaensen–Csajbók–Weiner (Prop. 4.3, trace-lift existence); retained scope is higher-characteristic exclusion and structural reduction.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-20-5.md)

---

# The sharp four-special-direction threshold persists over prime-power fields

**Theorem (full proof draft of the extension target).** Let $`p\ge5`$ be prime and $`h\ge1`$. There is an ordinary point set with exactly four non-equidistributed directions in $`\mathrm{AG}(2,p^h)`$ if and only if $`p\in\{5,7,11,13,17\}`$. Moreover, no finite translation plane of characteristic $`p\ge19`$ has such a set. For fixed k≥4, no finite translation plane of characteristic $`p\ge(2k+1)^2`$ has an ordinary point set with exactly k non-equidistributed directions.

*Conventions (verification campaign).* A direction is special (non-equidistributed) for $`S`$ if
the lines of that parallel class do not all meet $`S`$ in the same number of points; "ordinary"
means a set, not a multiset; $`\mathrm{AG}(2,p^h)`$ is the Desarguesian plane. The "if" direction
(existence for $`p\in\{5,7,11,13,17\}`$) is Wang's prime-field sets lifted by the trace map
(Adriaensen–Csajbók–Weiner, Prop. 4.3); the "only if" direction and the translation-plane
statements are proved in §§1–3 using Wang's prime-field theorem $`T_4=17`$ at the last step.

This answers a precise existence version of Wang's [§8 "Concluding remarks", item 3 of v2](https://arxiv.org/abs/2609.20495) (originally cited as "Section 9, item 3") suggestion to study the prime-power case. The exact prime-field threshold and its five exceptional primes were already proved by Wang. We do not count that as our result. A structural description in the Desarguesian case for p≥5 is given below; affine-equivalence counts and small-characteristic structural classification are not claimed.

## 1. Radon reconstruction and additive degree

Let $`q=p^h`$, $`V`$ be the $`2h`$-dimensional $`\mathbb F_p`$-space of the translation plane, and $`L_i:V\to W_i`$ be the quotient by its ith spread component (so $`|W_i|=q`$). Any two such projections are independent on a uniform point, since their kernels are complementary. For a set $`S`$ with $`k<q+1`$ special directions, write $`|S|=qm`$ using an equidistributed direction. List the special directions as 1,…,k. Let $`b_i(t)`$ be the occupancy of the affine line $`L_i=t`$. Summing the occupancies of all $`q+1`$ lines through a point, every other point is counted once and the point itself $`q+1`$ times. Thus

```math
q\,1_S(v)=\sum_{i=1}^k b_i(L_i(v))-(k-1)m. \qquad (1)
```

If $`S`$ contains a complete line, its direction must be special (or $`S=V`$). Remove all complete lines in that direction. This subtracts the same occupancy from each line in every other direction, so the other special directions persist; the chosen direction stays special because a line is now empty while the remainder is nonempty (otherwise the original set had only one special direction). Because all other directions meet the removed lines, the remainder has no complete line. We can therefore assume $`0\le b_i<q`$.

Reduce (1) modulo q. Apply one additive difference in the kernel of each of the other $`k-1`$ projections. They eliminate all other terms; as each such kernel maps onto $`W_i`$, the $`(k-1)`$st iterated differences of $`b_i`$ vanish for arbitrary steps. In particular write $`d=k-2`$. Assume $`d<p`$. For any fixed step $`a`$, $`\Delta_a^{d+1}=0`$ on this degree-bounded space of functions, and $`(1+\Delta_a)^p=1`$ since all translations have exponent p. Thus $`p\Delta_a`$ multiplied by an operator of the form $`1+N`$ with $`N`$ nilpotent is zero, by the binomial theorem and divisibility $`\binom{p}{r}`$ by p for $`1\le r<p`$. Inverting $`1+N`$ gives $`p\Delta_a b_i=0`$ modulo q. All values of $`b_i`$ consequently have a common residue $`\delta_i`$ modulo $`q/p`$. Using the range $`0\le b_i<q`$, write uniquely

```math
b_i(t)=\delta_i+(q/p)[H_i(t)]_p,\quad 0\le\delta_i<q/p .
```

Here $`H_i:W_i\to\mathbb F_p`$ is nonconstant and still has vanishing $`(d+1)`$-fold differences. It is an ordinary reduced polynomial of total degree ≤d in additive coordinates: the coordinatewise Newton basis $`\prod_j\binom{x_j}{a_j}`$, $`0\le a_j<p`$, has coefficients given by the corresponding iterated differences at the origin, which vanish when $`\sum a_j>d`$.

## 2. A variance bound without a discrepancy logarithm

For $`T`$ uniform on $`W_i`$, write $`Z=[H_i(T)]_p/p`$ and $`\nu=\mathbb E Z`$. Let $`D=\deg H_i`$. A highest-degree homogeneous part is nonzero at some step $`a`$ because $`D<p`$. On every affine line in that step, the polynomial in one scalar has exact degree D and the same nonzero leading coefficient. The classical one-variable Weil bound, averaged over these lines, gives

```math
|\mathbb E e^{2\pi i jZ}|\le (D-1)/\sqrt p
\quad (p\nmid j).
```

Since $`(Z-\nu)^2\ge \mathrm{dist}(Z-\nu,\mathbb Z)^2`$, use the absolutely convergent real Fourier series

```math
\mathrm{dist}(z,\mathbb Z)^2
=1/12+\sum_{j\ge1}(-1)^j\cos(2\pi jz)/(\pi^2 j^2).
```

The j divisible by p contribute in absolute value at most $`1/(6p^2)`$; all other j contribute at most $`(D-1)/(6\sqrt p)`$. Thus

```math
\mathrm{Var}(b_i(T)/q)=\mathrm{Var}(Z)
\ge 1/12-(D-1)/(6\sqrt p)-1/(6p^2). \qquad (2)
```

By pairwise independence and (1), the sum of these variances over k special directions is $`\mathrm{Var}(1_S)\le1/4`$. But if $`p\ge(2k+1)^2`$, the k lower bounds (2) with $`D\le k-2`$ sum to more than 1/4: after multiplying by 12/k, the excess is at least $`(k-3)/(k(2k+1))-2/(2k+1)^4>0`$. This proves the claimed general gap. This refines, rather than originates, the prime-field variance method of Ghidelli–Kiss–Somlai.

## 3. Sharp four-direction reduction in characteristic at least 7

For $`k=4`$, the $`H_i`$ have degree ≤2. Identify the first two projections with $`x,y`$ on a common h-dimensional space W. The other two can be written $`x+y`$ and $`x+My`$ after invertible changes of coordinates, where $`M`$ and $`M-I`$ are invertible. This follows by using the first two kernels as coordinate spaces; each other linear projection restricts to isomorphisms on both coordinate spaces, and disjointness of the last two kernels gives invertibility of $`M-I`$. By (1), the polynomial $`\sum_i H_i(L_i)`$ is constant over $`\mathbb F_p`$: subtract the offsets in (1), then take differences and divide by $`q/p`$. Its linear and quadratic parts vanish separately.

For the polar forms $`B_i`$ of the quadratic parts, the mixed terms give $`B_3(x,y)=-B_4(x,My)`$. Symmetry forces $`B_4(Mx,y)=B_4(x,My)`$. Pure terms give

```math
B_1(x,y)=B_4(x,(M-I)y),\qquad B_2(x,y)=B_4(x,M(I-M)y).
```

Thus all four ranks agree and all four kernels coincide with $`U=\ker B_4`$; it is invariant under M and $`M-I`$. If the common rank is zero, all four polynomials are nonconstant affine linear and all four variances equal $`(p^2-1)/(12p^2)`$, contradicting their sum ≤1/4. If the common rank is ≥2, the usual quadratic Gauss sum improves the bound at nonzero frequencies to $`p^{-r/2}\le1/p`$, by diagonalizing the symmetric form over the odd field; a nonzero linear term on its kernel only makes the bias zero. With $`p\ge11`$, the four lower bounds $`1/12-1/(6p)-1/(6p^2)`$ again sum to more than 1/4. For p=7 and rank at least 3, the same bound with $`7^{-3/2}`$ in place of $`1/p`$ suffices. For p=7 and rank two, a profile either is uniform (if it has a nonzero linear part on the kernel) or has the distribution of $`x^2+a y^2+c`$ with independent uniform x,y, $`a`$ representing one of the two square classes, and arbitrary shift c. The exact least variance of its least residue divided by 7 is $`152/2401>1/16`$; one can check the two classes and seven shifts directly, using the included replay. Therefore the common rank must be one for all $`p\ge7`$.

Let $`\ell_i`$ be the linear terms on W. On U the relations $`\ell_1+\ell_3+\ell_4=0`$ and $`\ell_2+\ell_3+\ell_4\circ M=0`$ rule out exactly one or two nonzero restrictions. For two, if they are $`\ell_1,\ell_2`$ each must vanish independently, and if exactly one is among $`\ell_3,\ell_4`$ the relation not involving the nonzero member of $`\{\ell_1,\ell_2\}`$ kills that one as well (using invertibility of M on U). If the two are $`\ell_3,\ell_4`$, subtraction gives $`\ell_4\circ(M-I)=0`$, so both vanish. A nonzero restriction makes that digit exactly uniform in $`\mathbb F_p`$ by averaging along U. At least three uniform variances plus the fourth bound (2) for $`D\le2`$ total at least

```math
\frac13-\frac1{6\sqrt p}-\frac1{2p^2}>\frac14\qquad(p\ge7).
```

Consequently all linear terms vanish on U.

Pick a nonzero linear functional $`\varphi:W\to\mathbb F_p`$ with kernel U. On the quotient, $`M`$ acts by a scalar $`\lambda\notin\{0,1\}`$ since $`M,M-I`$ preserve U and are invertible there and on the quotient. Each occupancy is now a function of one of $`\varphi(x),\varphi(y),\varphi(x)+\varphi(y),\varphi(x)+\lambda\varphi(y)`$. Equation (1) makes $`S`$ the pullback of a Boolean point set $`S_0\subseteq\mathbb F_p^2`$ under $`(\varphi,\varphi)`$. The four prime-field directions are special for $`S_0`$, since for each original exceptional line the occupancy is $`q/p`$ times the corresponding prime-line occupancy. All other prime directions are equidistributed: on a line of any other direction each of the four normalized projection variables is uniform, and (1) averaged over such a line is constant. By [Wang's prime-field classification](https://arxiv.org/abs/2609.20495), no such $`S_0`$ exists for $`p\ge19`$. This also proves rigidity of the reduced (no complete lines) configuration in characteristics 7, 11, 13 and 17, in every finite translation plane.

### The remaining characteristic 5

The same rank analysis leaves only ranks one and two. Indeed the Fourier bound for rank at least four now gives variance at least $`1/12-1/150-1/150>1/16`$; for rank three, diagonal forms $`x^2+y^2+a z^2`$ in the two determinant classes and their five shifts have minimum $`44/625>1/16`$, as checked exactly below. In each rank a nonzero linear term on the radical gives the uniform distribution with variance $`2/25`$. At ranks one and two the least nonuniform normalized variances are $`4/125`$, $`36/625`$, respectively. The same linear-relations argument on U forces either no or at least three uniform profiles, and $`3(2/25)+4/125>1/4`$. Thus every profile descends to the common quotient of dimension equal to the rank.

For rank two, let $`Q_4`$ have matrix $`\mathrm{diag}(1,r)`$ on that quotient, where $`r=1,2`$ represent the only two nondegenerate congruence classes. Then $`M=\begin{pmatrix}a&rb\\b&d\end{pmatrix}`$ for $`a,b,d\in\mathbb F_5`$, with M and M−I invertible. This normal form follows from the same self-adjointness relation; every congruence class of nondegenerate odd-field quadratic form is determined by dimension and determinant square class. Because $`Q_3,Q_4`$ are nondegenerate, choose translations of the two arguments $`x+y`$ and $`x+My`$ to eliminate their linear terms (the map from (x,y) to those two arguments is invertible). The linear terms of $`Q_1,Q_2`$ then vanish by the two linear relations. The remaining profiles are fully determined by the two matrices and four constants in $`\mathbb F_5`$.

Enumerate the two choices of r, the $`5^3`$ choices of (a,b,d), and $`5^4`$ choices of the profile constants, rejecting singular M or M−I or a sum of variances exceeding 1/4. The reproducible exact enumeration in checks/check_four_special_char5_rank2.py finds 160 admissible matrix choices and 2,544 variance-compatible constant tuples. For every tuple it evaluates the sum of the four least-residue digits on the 625 pairs $`(x,y)\in\mathbb F_5^2\times\mathbb F_5^2`$. None takes precisely two values differing by 5, as (1) requires for a nonempty proper Boolean set. Thus rank two is impossible. Rank one gives the same one-dimensional pullback as above, including $`\lambda\notin\{0,1\}`$, completing the structural reduction also at p=5. This last finite step is computer-assisted; it is not needed for the sharp existence cutoff.

## 4. Existence for all five exceptional characteristics in the Desarguesian case

Take any of Wang's sets in $`\mathrm{AG}(2,p)`$ with exactly four special directions. Lift under $`(x,y)\mapsto(\mathrm{Tr}(x),\mathrm{Tr}(y))`$, where Tr is the nonzero field trace $`\mathbb F_q\to\mathbb F_p`$. For a prime-field slope (or the vertical direction) the image of each line is a prime affine line, with fibers of size $`q/p`$, and all prime lines of that slope occur. If a slope $`a\notin\mathbb F_p`$, then the two functionals $`x\mapsto\mathrm{Tr}(x)`$, $`x\mapsto\mathrm{Tr}(ax)`$ are independent over $`\mathbb F_p`$ by nondegeneracy of the trace pairing; the image of each line is all of the prime plane with equal fibers, hence those directions are equidistributed. This is the general trace-lifting principle in [Adriaensen–Csajbók–Weiner, Definition 4.1 and Proposition 4.3](https://arxiv.org/abs/2609.40023), credited rather than claimed.

### Structural description in the Desarguesian case for p≥5

For a Desarguesian plane one may take M to be multiplication by $`\lambda'\in\mathbb F_q\setminus\{0,1\}`$. A rank-one quotient on which M acts by $`\lambda\in\mathbb F_p`$ forces $`\lambda'=\lambda`$: otherwise multiplication by $`\lambda'-\lambda`$ is invertible, whereas its image lies in U. Then write $`\varphi(z)=\mathrm{Tr}(a z)`$ for $`a\ne0`$ using nondegeneracy of the trace pairing, and absorb a into a uniform coordinate scaling. Thus, up to affine change of coordinates, every reduced set in characteristics $`5,7,11,13,17`$ actually is a coordinatewise trace lift of one of Wang's prime-field configurations without a complete line. Indeed if the base set had a complete line then so would the lift. The original set is obtained from such a lift by adding back a possibly empty union of complete parallel lines, disjoint from the lift, in one of its four special directions.

Conversely, these additions preserve the four directions: all other occupancies change uniformly and the chosen direction stays special because a newly added line is full while some previously occupied and not-full line is untouched. Consequently the description accounts for all such ordinary sets for $`p\ge5`$, as a construction, not a list of inequivalent lift-and-addition parameters. No uniqueness for the chosen presentation is asserted.

## Checks and prior work

- [Ghidelli–Kiss–Somlai, Theorem 1.3 and §6](https://arxiv.org/abs/2609.21779): prime-field nonexistence for a smaller range and the independent-projections second moment. [Adriaensen–Szőnyi–Weiner](https://arxiv.org/abs/2411.19201) study additive-degree restrictions for mod-special projections over extension fields. The argument here includes its needed degree lemma from scratch for the projected residue modulus $`q`$.
- [Wang, arXiv:2609.20495](https://arxiv.org/abs/2609.20495): exact prime-field classification and $`T_4=17`$, not ours; the existing companion replay independently reproduces the prime-field boundary, including the same $`p=17`$ witness.
- (verification campaign) [Adriaensen–Szőnyi–Weiner, Theorem 1.7](https://arxiv.org/abs/2411.19201) is the degree bound $`\deg\le k-2`$ for projection functions of multisets with $`k`$ (mod-)special directions in Desarguesian $`\mathrm{AG}(2,q)`$; §1 reproves the needed residue-modulus version in every translation plane. The existence half of the theorem is exactly Wang's sets lifted by [Adriaensen–Csajbók–Weiner, Prop. 4.3](https://arxiv.org/abs/2609.40023) (lift from $`\mathrm{AG}(2,p)`$ to $`\mathrm{AG}(2,p^h)`$). Wang's $`T_4=17`$ (Corollary 1.3) is computer-assisted for $`19\le p<2048`$; the bundled `checks/check_four_special_prime.py` together with bound (2) for $`D=2`$ (four variances sum to more than $`1/4`$ once $`p\ge67`$) gives an independent check of the prime-field boundary.
- (verification campaign) For prime fields ($`h=1`$) the general-$`k`$ gap of §2 is also in Z. He, *Sharp prime thresholds for five, six and seven special directions*, Zenodo 24801357 (record created 3 December 2026), which proves $`p\le4k^2`$ for every prime admitting exactly $`k\ge4`$ special directions by the same Weil-variance method; the translation-plane and prime-power version is only here.
- Candidate new results: the improved large-characteristic gap for all translation planes, the rank-one reduction in characteristic ≥5, and the sharp threshold across all Desarguesian extension fields (with the upper exclusion in all translation planes). Not peer-reviewed or priority-certified.

## Reproducibility (verification campaign)

Both scripts are pure Python 3 (standard library), run from this directory, and finish in well
under a second:

- `python3 checks/check_four_special_prime.py` — for each prime $`5\le p\le61`$, exhausts the
  normalized four-quadratic profiles ($`H_4=t s^2`$, $`t`$ a square-class representative, the
  other three forced by the relations of §3 with a common vertex, $`\lambda\in\{2,\dots,p-1\}`$,
  all means $`m`$ and constants) and tests the mean, variance and Booleanity conditions; valid
  profiles exist exactly for $`p=5,7,11,13,17`$. It also checks the exact minima $`6/121`$, $`8/169`$
  and the $`p=7`$ rank-two minimum $`152/2401`$ used in §3. Expected last line:
  `PASS: rank-two variance at characteristic 7`.
- `python3 checks/check_four_special_char5_rank2.py` — the characteristic-5 rank-two exclusion
  of §3 (160 normal forms, 2,544 variance-compatible constant tuples, no Boolean sum) and the
  rank 1–3 variance minima $`4/125`$, $`36/625`$, $`44/625`$. Expected last line:
  `PASS: exact characteristic-5 variance minima in ranks 1–3`.

Role: the headline existence/nonexistence statement uses no bundled computation beyond Wang's
cited theorem; the characteristic-5 enumeration and the exact $`p=7`$ rank-two value are
theorem-critical for the structural reduction in characteristics 5 and 7; the prime-field scan is
an independent check of Wang's threshold.
