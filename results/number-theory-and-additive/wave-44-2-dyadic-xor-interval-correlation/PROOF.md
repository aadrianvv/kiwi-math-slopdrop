> **ID:** `Wave 44.2` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2024
> **Target / Source:** [MathOverflow 484868](https://mathoverflow.net/q/484868)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A direct formula for XOR triples of upper binary intervals

**Theorem (exact target).** Let n≥1, N=2^n, (A_s=[N-s,N)) and (A_t=[N-t,N)) in binary coordinate notation. For every (0≤s,t≤N), set (h=N-t). Then

```math
r(A_s,A_s,A_t) = s\,\mathbf{1}_{h=0} + \sum_{k=0}^{n-1} \bigl(2^{k+1} - \max(h,2^k)\bigr)_+ \bigl[s - \mathrm{dist}(s,2^{k+1}\mathbb{Z})\bigr].
```

Here dist is ordinary distance on the integer line; explicitly it is min(r,2^{k+1}−r) with r=s mod 2^{k+1}. This is a finite direct expression in the original inputs, not a recurrence, digit-state dynamic program, or sum over the pairs. It gives the unsettled (s≤N/2<t) range in [RFZ's 2024 question](https://mathoverflow.net/questions/484868/specific-counting-function-in-mathbbz-2n) in O(n) arithmetic terms; the (k=n−1) summand vanishes in that range.

## Proof: constant overlaps on XOR shells

XOR by N−1 sends ([N-s,N)) to (I_s=[0,s)). Applying this map to both summands preserves their XOR. For each fixed nonzero z define c_s(z)=#{x∈I_s:x⊕z∈I_s}, and let k be the highest set bit of z. XOR by z preserves each aligned block of size (L=2^{k+1}) and swaps the two halves inside it. Write s=qL+r. Every full block contributes L. The final partial block contributes zero if r≤L/2, since all its points lie in one half. Otherwise it consists of a full first half and r−L/2 points in the second, and precisely (2(r−L/2)) points stay in the block after XOR, independently of lower bits. Thus c_s(z)=qL+2(r−L/2)_+=s−min(r,L−r). Also c_s(0)=s. The shell [2^k,2^{k+1}) contains exactly ((2^{k+1}−max(h,2^k))_+) target outputs. Summing gives the theorem.

In particular, apart from z=0, the entire correlation is encoded by only n numbers. As a function of h the tail count is exactly piecewise linear on the dyadic shells; slopes are the negative of those overlap counts. If s≥1, the correlation support is exactly the smallest initial dyadic block of size at least s. In the case h≥N/2 only the leading-bit shell is used and the identity simplifies to the question's known (t(2s−N)_+).

## Different intervals, and higher base

For three arbitrary ordinary intervals of binary integers, decompose the first two as disjoint aligned dyadic blocks (at most 2n each via maximal blocks). If (B=u+[0,2^i)), (C=v+[0,2^j)) with aligned bases, their XOR output is exactly the block (K) of size (2^{max(i,j)}) containing (u⊕v). Every element of K is hit with multiplicity (2^{min(i,j)}): XOR the subspaces of low bits, and count fibers of their addition map. For a third interval J, sum (2^{min(i,j)}|K∩J|) over all block pairs to get a direct O(n²)-term formula, also allowing unequal s-parameters.

More generally, let (I_s) be the initial interval in the integer representation of ((\mathbb Z/p\mathbb Z)^n) (p≥2), with autocorrelation using **differences**. For z≠0, let k be its highest nonzero digit, b its value there, M=p^k, and write (s=QpM+aM+c) with (0≤a<p,0≤c<M). Then

```math
\begin{aligned} \#\{x\in I_s : x+z\in I_s\} &= QpM + M\,\bigl|[0,a)\cap([0,a)-b)\bmod p\bigr|\\ &\quad + c\,\bigl(\mathbf{1}_{(a+b)\bmod p < a} + \mathbf{1}_{(a-b)\bmod p < a}\bigr). \end{aligned}
```

All full pM blocks contribute fully as before. Inside the partial block, a full slabs and at most one partial slab are indexed by their kth digit. Translation by nonzero b cannot send the partial slab to itself. Two full slabs contribute M per valid ordered slab step, and entering or leaving the partial slab contributes c in either case. Lower digits again do not matter. All target outputs by (k,b) form ordinary intervals ([bM,(b+1)M)), so a direct sum over those classes evaluates any ordinary interval target. One must not replace differences by sums in odd base.

## Prior and scope

The query's own simple cases are reproduced, not novel. [Left to Solve PR 61557](https://github.com/lefttosolve2/open-math-agents/pull/61557) formalized a different exact bit-by-bit dynamic-programming table. Its [statement review](https://lefttosolve.com/p/mo-484868) explicitly identified the outstanding request as a direct formula rather than that recursion. The nonrecursive overlap identity and shell formula above answer that request. Targeted searches of the exact ID plus dyadic autocorrelation, overlap and XOR shell keywords did not locate an equivalent direct formula. It is an elementary result and priority is provisional.

The replay checks every pair of original parameters through n=7, then independent randomized interval and higher-base cases. No post to the forum or agents was made.

## The formula is also the global minimum over all sets with these sizes

For any real functions f,g,h on the binary group, their trilinear sum `Σ_{x,y} f(x)g(y)h(x⊕y)` does not decrease if the three functions are each sorted in descending order in binary integer order. Here is a two-point proof, given as a structural companion rather than a separate publication claim.

In a fixed nonzero direction d, pair x with x⊕d. Write each pair's smaller member first. The smaller members have the highest nonzero bit of d equal to zero; they form a subgroup complementary to {0,d}. Thus, for any pair labels u,v in this subgroup, their output pair has label u⊕v with exactly the ordinary two-point addition rule on the orientation bits. For each of the three pairs, write S for the sum of its function values and Δ for the value at the smaller point minus that at the larger. The four summands over the first two orientation bits have total

```math
(S_f S_g S_h + \Delta _f \Delta _g \Delta _h)/2 .
```

Sorting within all pairs in direction d preserves each S and replaces each Δ by |Δ|, so the total cannot decrease. If one function changes, the sum of position indices weighted by all three values strictly decreases. Each function is only permuted through finitely many configurations, so repeatedly applying any direction that changes at least one array eventually stops. At termination all functions are sorted: for any x<y the direction d=x⊕y compares that exact pair. This proves the claimed finite rearrangement inequality.

In particular, for fixed |U|=a, |V|=b, |W|=c the maximum of r(U,V,W) is reached by the three initial intervals. The minimum follows by applying this maximum to the complement of W, since r(U,V,W)=ab−r(U,V,W^c); it is reached by initial intervals for the summands and an upper interval for the target. In the equal-size case, simultaneously translating the first two by N−1 preserves every XOR, giving exactly the three upper intervals in the source question. Thus the boxed formula evaluates that global minimum. Related rearrangement and compression techniques are classical; no priority assertion is needed for this companion.
