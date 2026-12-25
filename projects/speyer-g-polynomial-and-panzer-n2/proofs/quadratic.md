# Quadratic nonnegativity in arbitrary rank

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2a.md) · [Lean theorem and replay](../LEAN-P2A-REPLAY.md)
>
> **Lean ranked closure (2026-12-25):** `KiwiLean.Speyer.Structure.speyer_p2a_quadratic` proves both ranked obligations for every finite matroid: quadratic nonnegativity and connected-minor monotonicity. The [strict 191-module cold replay](../../../formalization/P2A-SCOPE.md) passed with 285 reports using only `propext`, `Classical.choice`, and `Quot.sound`; no external positivity or structural interface remains as a premise.

**Theorem.** For every matroid $`M`$, $`[t^2]g_M(t)\ge 0`$. For any connected minor $`N`$ of a connected matroid $`M`$, each with at least two elements, $`[t^2]g_M(t)\ge [t^2]g_N(t)`$.

This proof uses the permutahedral formula of [Fink–Shaw–Speyer, Theorems 3.6 and 3.8](https://arxiv.org/html/2411.19521v2#S3.SS4) (arXiv:2411.19521v2; these two statements are unchanged from v1 — the v2 sign correction concerns Lemma 4.1 and Theorem 1.5 of that paper, neither of which is used here), the [fixed-point deletion identity](../inputs/marked-localization.md) (proved in this packet), and the [Fink–Speyer formulas](https://arxiv.org/abs/1004.2403) for direct sums, 2-sums, and series and parallel connections ([FS12, Propositions 9.1–9.2 and Theorem 9.3]). No claim about the sign of a higher coefficient is used.

## Statement

Let $`M`$ be a matroid on a finite (possibly empty) set $`E`$, and write $`g_i(M)=[t^i]g_M(t)`$ for the coefficients of Speyer's $`g`$-polynomial, normalised as in (G1)–(G6) below. This is the second coefficient in [Speyer's positivity conjecture](https://arxiv.org/abs/math/0603551) ("the coefficients of $`g_M(t)`$ are nonnegative", restated as Conjecture 1.2 of [Fink–Shaw–Speyer](https://arxiv.org/html/2411.19521v2)).

1. $`g_2(M)\ge0`$.
2. If $`M`$ is connected, $`|E|\ge3`$, and $`e\in E`$ is such that both $`M\setminus e`$ and $`M/e`$ are connected, then $`g_2(M)\ge g_2(M\setminus e)+g_2(M/e)`$; more precisely the signed identity (1) below holds for every $`2\le i\le \mathrm{rk}\,M`$.
3. If $`M`$ is connected and $`N`$ is a connected minor of $`M`$ with $`|E(N)|\ge2`$, then $`g_2(M)\ge g_2(N)`$.
4. If $`M`$ is connected, $`|E|\ge3`$, and exactly one of $`M\setminus e`$, $`M/e`$ is connected, then $`g_M(t)`$ equals the $`g`$-polynomial of that connected minor.

Nothing is claimed about the sign of $`g_i`$ for $`i\ge3`$.

## Setup and notation

*Matroids.* $`\mathrm{rk}`$ or $`r_M`$ is the rank function, $`r=\mathrm{rk}\,M`$, $`n=|E|`$, and $`n-r`$ is the corank. $`M\setminus e`$ and $`M/e`$ are deletion and contraction, $`M^\perp`$ (or $`M^*`$) the dual, $`c(M)`$ the number of connected components. A connected matroid on at least two elements has no loops and no coloops. $`\beta(M)`$ is Crapo's beta invariant. For matroids $`A`$, $`B`$ on ground sets meeting in a single element $`p`$ that is neither a loop nor a coloop of either, $`S(A,B)`$ and $`P(A,B)`$ are the series and parallel connections at $`p`$, and $`A\oplus_2B=S(A,B)/p=P(A,B)\setminus p`$ is the 2-sum ([Oxley, *Matroid Theory*, 2nd ed., §7.1](https://doi.org/10.1093/acprof:oso/9780198566946.001.0001), Propositions 7.1.14–7.1.15).

*The $`g`$-polynomial.* $`g_M(t)\in\mathbb Z[t]`$ is the matroid invariant introduced by Speyer (A matroid invariant via the K-theory of the Grassmannian, Adv. Math. 221 (2009); arXiv:math/0603551) for matroids realizable in characteristic zero and extended to all matroids by Fink–Speyer (K-classes for matroids and equivariant localization, Duke Math. J. 161 (2012); arXiv:1004.2403). We use the same normalisation as Fink–Shaw–Speyer §1. The facts used are:

* (G1) $`g_\varnothing=1`$, and $`g_M=0`$ if $`M`$ is nonempty and has a loop or a coloop.
* (G2) $`g_{M_1\oplus M_2}=g_{M_1}g_{M_2}`$ ([FS12, Prop. 9.2]; FSS Prop. 1.3).
* (G3) $`g_{M^\perp}=g_M`$ ([FS12, Prop. 9.1]; [Spe09, Prop. 6.3]).
* (G4) For nonempty $`M`$ the constant term is $`0`$, $`\deg g_M\le\min(r,n-r)`$, and $`g_1(M)=\beta(M)\ge0`$ ([Spe09, Theorem 5.1]; FSS §1). In particular $`g_{\mathrm U_{1,2}}=t`$.
* (G5) If $`A`$, $`B`$ are connected, each on at least two elements, glued at $`p`$, then $`g_{S(A,B)}=g_{P(A,B)}=g_{A\oplus_2 B}=g_Ag_B/t`$ ([FS12, Theorem 9.3], which states $`F^0_{S(A,B)}=F^0_{P(A,B)}=F^0_{A\oplus_2B}=F^0_{A\oplus B}/(1-uv)`$ for the generating function whose specialisation is $`g`$).
* (G6) The permutahedral formula below (FSS Theorem 3.8, quoting Berget–Eur–Spink–Tseng, Theorem 10.12).

*Permutahedral notation (FSS §§2–3).* $`\Sigma_E`$ is the permutahedral fan in $`\mathbb R^E`$ (maximal cones = total orders of $`E`$), $`\mathrm{PPoly}(\Sigma_E)`$ its ring of piecewise polynomials, and $`f\ast\mu`$ the action of piecewise polynomials on Minkowski weights. $`[\Sigma_E]`$ is the fundamental weight; products of piecewise polynomials correspond to stable intersection: $`(fg)\ast[\Sigma]=(f\ast[\Sigma])\cap_{\mathrm{stab}}(g\ast[\Sigma])`$ (FSS Theorem 2.11), and if $`f\ast[\Sigma]`$ and $`g\ast[\Sigma]`$ are nonnegative Minkowski weights then so is $`(fg)\ast[\Sigma]`$ (FSS Corollary 2.12). Minkowski weights of dimension one (the lineality line) are identified with $`\mathbb R`$; we write $`\deg`$ for this identification. For generic $`z\in\mathbb R^E`$ let $`b_1,\dots,b_r`$ be the $`z`$-maximal (greedy) basis of $`M`$ sorted by decreasing $`z`$, and $`c_1,\dots,c_{n-r}`$ the complementary cobasis sorted by increasing $`z`$. Put

```math
x_p=z(b_p),\qquad y_q=-z(c_q),\qquad c_k(\mathcal S^*_M)=e_k(x_1,\dots,x_r),\qquad c_k(\mathcal Q_M)=e_k(y_1,\dots,y_{n-r}),
```

which extend to piecewise polynomials on $`\Sigma_E`$ (FSS (3.1)–(3.2)). If $`M`$ is coloop-free then $`y_1=\alpha:=-\min_{a\in E}z(a)`$; we write $`y'_M=(y_2,\dots,y_{n-r})`$ for the remaining quotient roots. $`\mathrm{Berg}(M)`$ is the Bergman fan as an $`r`$-dimensional Minkowski weight, $`\mathrm{Berg}^\ell(M)`$ its $`\ell`$-thickening, and $`\mathrm{Crem}`$ is $`z\mapsto -z`$.

**Theorem 3.6 of FSS** (= BEST Proposition 7.4). $`c_{n-r-\ell}(\mathcal Q_M)\ast[\Sigma_E]=\mathrm{Berg}^\ell(M)`$ and $`c_{r-\ell}(\mathcal S_M^*)\ast[\Sigma_E]=\mathrm{Crem}^*\mathrm{Berg}^\ell(M^\perp)`$. In particular both are nonnegative Minkowski weights, and $`\mathrm{Berg}(M)=c_{n-r}(\mathcal Q_M)\ast[\Sigma_E]`$.

**Theorem 3.8 of FSS.** If $`M`$ is coloop-free on $`n\ge2`$ elements, then for every $`i`$

```math
g_i(M)=(-1)^{c(M)-1}\deg\Big(\big(e_{i-1}(y'_M)\,c_{r-i}(\mathcal S_M^*)\,c_{n-r}(\mathcal Q_M)\big)\ast[\Sigma_E]\Big)
=(-1)^{c(M)-1}\big(e_{i-1}(y'_M)\ast\mathrm{Berg}(M)\big)\cap_{\mathrm{stab}}\mathrm{Crem}^*\mathrm{Berg}^i(M^\perp).
```

(The first form is the last display before "Using Theorem 2.11" in the FSS proof; the second is the theorem as stated.) For a matroid $`N`$ on $`E`$ and a piecewise polynomial $`f`$ of the complementary degree we write $`\langle f,N\rangle=\deg\big(f\ast\mathrm{Berg}(N)\big)`$, so that $`g_i(N)=(-1)^{c(N)-1}\langle e_{i-1}(y'_N)\,c_{\mathrm{rk}N-i}(\mathcal S_N^*),N\rangle`$ for coloop-free $`N`$ on at least two elements.

## 1. A mixed intersection identity

Suppose $`M`$, its deletion $`D=M\setminus e`$, and its contraction $`K=M/e`$ are connected, with $`D,K`$ both on at least two elements. Put $`r=\mathrm{rk}M`$, so the two minors have ranks $`r`$ and $`r-1`$. On a cone of the permutahedral fan of the old ground set, let $`u`$ be the quotient root given by the negative coordinate of the first old element in descending greedy order for which the prefix spans $`e`$ in $`M`$. If its coordinate is tied, the numerical value is independent of tie choices. Equivalently, on each maximal cone the greedy basis of $`K`$ is obtained from the one of $`D`$ by discarding this pivot. Thus the quotient roots for $`K`$ are the quotient roots for $`D`$ with $`u`$ adjoined, and the basis root removed is $`-u`$ in the conventions of Fink–Shaw–Speyer. These identities are identities of piecewise polynomials. Write

```math
q_j=e_j(y'_D),\qquad C_j=c_j(\mathcal S_K^*),
```

where $`y'_D`$ omits its hyperplane root $`\alpha`$, and use $`C_j=q_j=0`$ for $`j<0`$. Both minors are coloopless, so each first quotient root is $`\alpha`$, even if the pivot has the same numerical value. The three root identities we need are

```math
e_j(y'_K)=q_j+u q_{j-1},\qquad
c_j(\mathcal S_D^*)=C_j-u C_{j-1},\qquad
\mathrm{Berg}(K)=u\ast\mathrm{Berg}(D).
```

The third follows by multiplying the quotient-root lists in top degree, and applying Theorem 3.6 to the top quotient Chern class of each matroid. In it $`\ast`$ denotes the action of piecewise polynomials on Minkowski weights.

*Details of the pivot and the root identities.* Fix $`z`$ in the interior of a maximal cone and list the old elements as $`\sigma_1,\dots,\sigma_n`$ with $`z(\sigma_1)>\dots>z(\sigma_n)`$; put $`P_k=\{\sigma_1,\dots,\sigma_k\}`$. The greedy basis of a matroid consists of the $`\sigma_k`$ at which the prefix rank jumps. Let $`j`$ be least with $`e\in\mathrm{cl}_M(P_j)`$. Since $`r_K(P_k)=r_M(P_k\cup e)-1`$ and $`r_D(P_k)=r_M(P_k)`$, we get $`r_K(P_k)=r_D(P_k)`$ for $`k<j`$ and $`r_K(P_k)=r_D(P_k)-1`$ for $`k\ge j`$. Moreover $`\sigma_j\notin\mathrm{cl}_M(P_{j-1})`$ (otherwise $`e\in\mathrm{cl}_M(P_{j-1})`$), so $`D`$ jumps at $`j`$ and $`K`$ does not, while all other jumps agree. Hence $`B_K=B_D\setminus\{\sigma_j\}`$ and the cobasis of $`K`$ is that of $`D`$ together with $`\sigma_j`$. Put $`u=-z(\sigma_j)`$. Then $`c(\mathcal S_D^*)=c(\mathcal S_K^*)\,(1-u)`$ and $`c(\mathcal Q_K)=c(\mathcal Q_D)\,(1+u)`$ on this cone. Because $`D`$ has no coloop, the last element $`\sigma_n`$ is not in $`B_D`$ (it would be a coloop), so $`j<n`$ and $`\sigma_n`$ lies in both cobases; thus $`y_1=\alpha=-z(\sigma_n)`$ for both $`D`$ and $`K`$, and $`y'_K=y'_D\cup\{u\}`$. This gives the first two identities, and $`c_{n-r}(\mathcal Q_K)=u\,c_{n-r}(\mathcal Q_D)`$, which by Theorem 3.6 (with $`\ell=0`$) gives the third. Globally $`u=c_1(\mathcal Q_K)-c_1(\mathcal Q_D)`$ is a piecewise linear function on $`\Sigma_E`$, and each identity holds on the dense union of open maximal cones, hence as piecewise polynomials.

Let $`\langle f,N\rangle`$ mean the degree of $`f\ast\mathrm{Berg}(N)`$ in complementary degree, and put $`j=r-i`$ where $`2\le i\le r`$. Connectedness gives positive global sign in Theorem 3.8 ($`c(M)=c(D)=c(K)=1`$; $`D`$, $`K`$ are coloop-free on at least two elements). The diagonal formulas are

```math
g_i(D)=\langle(C_j-uC_{j-1})q_{i-1},D\rangle,
\qquad
g_i(K)=\langle C_{j-1}(q_{i-1}+u q_{i-2}),K\rangle.
```

(For $`K`$, of rank $`r-1`$, the Chern factor is $`c_{(r-1)-i}(\mathcal S_K^*)=C_{j-1}`$.) The second expression also vanishes when $`j=0`$, as it should. The localization identity proved in the linked note says

```math
g_i(M)=\langle C_j(q_{i-1}+u q_{i-2}),D\rangle.
```

Subtract the first diagonal expression from this and then use $`u\ast\mathrm{Berg}(D)=\mathrm{Berg}(K)`$ in both resulting terms:

```math
g_i(M)-g_i(D)=\langle u\,C_j q_{i-2}+u\,C_{j-1}q_{i-1},D\rangle=\langle C_j q_{i-2}+C_{j-1}q_{i-1},K\rangle .
```

Subtract the second diagonal formula; the two $`C_{j-1}q_{i-1}`$ terms cancel. The result is

```math
g_i(M)-g_i(D)-g_i(K)
=\big\langle c_{r-i}(\mathcal S_D^*)q_{i-2}, K\big\rangle. \qquad (1)
```

The point specific to the quadratic is that $`q_0=1`$. No filtered quotient Chern product is left. By Theorem 3.6, $`c_{r-2}(\mathcal S_D^*)`$ capped with the complete permutahedral fan is the Cremona pullback of a thickened Bergman cycle, $`\mathrm{Crem}^*\mathrm{Berg}^2(D^\perp)`$, and is effective. Intersect it stably with the effective Bergman cycle $`\mathrm{Berg}(K)`$ of $`K`$, which by Theorem 3.6 is the top quotient Chern class of $`K`$ acting on the fundamental weight of the old ground set. Stable intersection of effective cycles is effective (FSS Corollary 2.12), and the result is a one-dimensional weight (dimensions: $`r-2`$ codimension against the $`(r-1)`$-dimensional $`\mathrm{Berg}(K)`$), so its degree is nonnegative. It follows that $`g_2(M)\ge g_2(D)+g_2(K)`$ when the three matroids are connected in the stated sense. Equation (1) does not give the same sign conclusion for $`i>2`$.

## 2. Disconnected minors and induction

The standard series/parallel connection decomposition says that if $`M`$ is connected and $`M\setminus e`$ is disconnected then $`M`$ is the iterated series connection at $`e`$ of connected pieces, with $`e`$ a nonloop and noncoloop in each. Dually, if $`M/e`$ is disconnected, use a parallel connection. See [Brylawski's series/parallel networks paper](https://doi.org/10.2307/1995423) and [Oxley, Theorem 7.1.16](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=270). To compare the polynomials, associate an iterated series connection as $`S(A,B)`$ at the final join. Contracting the join point gives $`A\oplus_2 B`$. The series-connection and 2-sum formulas both give $`g_Ag_B/t`$; the same reasoning in the dual handles the parallel case. Thus the connected minor left in the disconnected-minor cases has exactly the original polynomial. The existence of a connected minor on the old ground follows also from the same connection description, or the standard connected deletion–contraction lemma.

*Details.* Let $`M`$ be connected with $`|E|\ge3`$. By [Oxley, Theorem 4.3.1], for every $`e`$ at least one of $`M\setminus e`$, $`M/e`$ is connected. Suppose $`M\setminus e=M_1\oplus M_2`$ with $`M_1`$ a component and $`M_2`$ the (nonempty) sum of the others. Oxley Theorem 7.1.16 gives $`M=S(A,B)`$ with $`A=M/E(M_2)`$ on $`E(M_1)\cup e`$ and $`B=M/E(M_1)`$ on $`E(M_2)\cup e`$, both on at least two elements, and Oxley Proposition 7.1.17 shows $`A`$, $`B`$ connected. Then $`M/e=S(A,B)/e=A\oplus_2B`$ (Oxley 7.1.15(iv)), and (G5) gives $`g_M=g_Ag_B/t=g_{M/e}`$. If instead $`M/e`$ is disconnected, apply this to $`M^\perp`$, whose deletion $`M^\perp\setminus e=(M/e)^\perp`$ is disconnected, and use (G3): $`g_M=g_{M^\perp}=g_{M^\perp/e}=g_{(M\setminus e)^\perp}=g_{M\setminus e}`$. This proves part 4 of the Statement.

Induct on the ground-set size. A connected matroid with two elements has polynomial $`t`$, and a singleton or the empty ground contributes no quadratic term. In a larger connected matroid choose any element. If both minors are connected use (1) and the induction hypothesis; otherwise use the preceding equality with the smaller connected matroid. For a disconnected matroid with a loop or coloop the polynomial is zero, with the usual empty-matroid convention $`g_\varnothing=1`$. Otherwise direct sums multiply; every nonempty connected component contributes a polynomial with zero constant term and nonnegative linear coefficient $`\beta`$. Hence for two components the quadratic is a product of the two linear coefficients, and for three or more it is zero.

The connected-minor monotonicity now follows in a single connected deletion or contraction, since in (1) the other quadratic is nonnegative, and in the disconnected-minor case we have equality. Apply this one step at a time along a connected minor chain given by the Brylawski–Seymour connected-minor theorem ([Oxley, Proposition 4.3.7 and Corollary 4.3.8](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=143): if $`N`$ is a connected minor of the connected matroid $`M`$ and $`e\notin E(N)`$, then $`M\setminus e`$ or $`M/e`$ is connected with $`N`$ as a minor). Each intermediate matroid has at least $`|E(N)|\ge2`$ elements, so each step has the form of §1 or of part 4. This proves the claimed monotonicity.

## Prior work and what is new

* **Not new (inputs).** The definition and the properties (G1)–(G5) of $`g_M`$ are due to Speyer (2009) and Fink–Speyer (2012); $`g_1=\beta`$ is [Spe09, Theorem 5.1]. The permutahedral formula (G6) is FSS Theorem 3.8 (arXiv:2411.19521v2), a reformulation of Berget–Eur–Spink–Tseng, *Tautological classes of matroids*, Theorem 10.12; the effectivity statements are FSS Theorem 3.6 (BEST Proposition 7.4) and Corollary 2.12 (Fulton–Sturmfels stable intersection). The connectivity facts are Oxley Theorems 4.3.1, 7.1.16, Propositions 4.3.7, 7.1.15, 7.1.17, Corollary 4.3.8 (Brylawski 1971, Seymour). Toric fixed-point localization for the [input identity](../inputs/marked-localization.md) is standard (Katz–Payne, arXiv:math/0703672).
* **Known special cases of the conclusion.** Speyer proved all coefficients nonnegative for matroids realizable over $`\mathbb C`$. For $`\min(r,n-r)\le3`$ every coefficient is nonnegative: $`g_2=\omega`$ when $`\min(r,n-r)=2`$, and $`g_2=\beta+\omega-1`$ for connected $`M`$ of rank three (from $`g_M(-1)=(-1)^{c(M)}=-1`$, [Spe09, Prop. 6.4]; corank three by duality), with $`\omega\ge0`$ by Berget–Fink (arXiv:2412.11759, Theorem E; also Eur–Fink–Larson, arXiv:2510.05207v2, Corollary 1.2); this is recorded e.g. in M. Larson's 2026 lecture notes on K-theoretic positivity (Corollary 5.39). All coefficients are nonnegative for sparse paving matroids (Ferroni–Schröter, arXiv:2208.04893, Theorem 9.21), split matroids (Gao–Xie, arXiv:2609.35550, Theorem 1.1), paving matroids (Wang, arXiv:2609.30597), and, combining FSS v2 Theorem 1.5 with $`\omega\ge0`$, for matroids all of whose proper-flat contractions are connected. Gao–Xie Theorem 1.2 is a positive deletion–contraction formula $`g_M=g_{M\setminus e}+g_{M/e}+t\,g_{N}`$ for connected split $`M`$ with connected minors, the split-matroid analogue of (1).
* **What this writeup adds.** The marked localization identity, the all-degree mixed identity (1) for every connected triple $`(M,M\setminus e,M/e)`$, and its consequence $`g_2(M)\ge g_2(M\setminus e)+g_2(M/e)`$, which yields $`g_2\ge0`$ for **all** matroids and monotonicity of $`g_2`$ along connected minors. A literature search (December 2026; see the review report) found no earlier statement of quadratic nonnegativity for all matroids of rank and corank at least four.

## Reproducibility

The proof uses no computation. The script [`checks/verify-quadratic-penultimate-small.py`](../checks/verify-quadratic-penultimate-small.py) is **SANITY-ONLY**: it enumerates all matroids on at most 7 elements up to isomorphism (independently of the proof's machinery), computes $`g_M`$ exactly from Theorem 3.8 by toric localization, and checks $`g_2\ge0`$, the marked localization identity, identity (1) in every degree, the inequality of §1, the equality of part 4, and connected-minor monotonicity. Replay instructions and the expected output are in [`checks/REPLAY.md`](../checks/REPLAY.md).
