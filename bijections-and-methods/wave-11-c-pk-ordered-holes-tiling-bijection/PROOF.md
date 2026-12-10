> **ID:** `Wave 11.C` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2021
> **Target / Source:** [Yap–Wehlau–Zaguia, Electron. J. Combin. 28(3), P3.18, §8 Q1](https://arxiv.org/abs/2101.12061)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Smaller cases are prior; retained contribution is the higher-k labeled-hole tiling model.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A uniform bijection for all P_k avoiders

Candidate answer to [Yap–Wehlau–Zaguia (2021), §8 Question 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i3p18/pdf/#page=40). Their $`P_k`$ is the POP with only the relation $`1>3`$ among its $`k`$ positions. The source asks for natural combinatorial objects for the avoidance set at $`k\ge5`$; its earlier marked-level model treats $`k=4`$.

**Objects.** Take a row of $`n`$ value sites, choose $`r=\min(n,k-3)`$ of the sites as holes, and mark the holes bijectively with $`1,\ldots,r`$. After gluing the remaining sites into a strip, tile that strip by monomers and dominoes. A domino pairs consecutive surviving sites even if one or more holes were between their original positions.

**Bijection.** Write $`m=n-r`$. Any occurrence of $`P_k`$ is an inversion $`\pi_i>\pi_j`$ with $`j-i\ge2`$ and at least $`k-3`$ positions following $`j`$. Conversely, given such an inversion, choose one intermediate position and $`k-3`$ following positions, thereby realizing $`P_k`$. Thus avoidance says exactly that the first $`m`$ positions have no nonadjacent inversion. This remains correct when $`n<k`$, for then $`m\le2`$.

The neighboring inversions of this prefix cannot touch: two touching inversions would imply a nonadjacent one by transitivity of $`>`$. The involved adjacent pairs and the remaining single positions form blocks. Between blocks all entries are increasing in value, so the first block consists of the smallest one or two surviving values, the second block of the next one or two, and so forth. Dominoes indicate reversed pairs. The omitted values are exactly the suffix entries: mark the site of the $`j`$-th suffix value with $`j`$. This defines the required tiling with labeled holes. Reverse the construction by reading the tiles in strip order (reading each domino's pair decreasingly), and then append the values on the holes in label order.

Consequently

```math
|\mathrm{Av}_n(P_k)|=(n)_r F_{m+1},
```

where $`F_0=0,F_1=1`$. This is an explicit reversible construction for every $`k\ge3`$, not a pairing by enumeration rank. The Fibonacci tiling for $`P_3`$ is already in the source; the claim is the direct all-$`k`$ labeled-hole extension. The $`k=4`$ marked-level bijection and numerical case are also prior. Search for relevant literature should target the direct generalized bijection, not rationality alone, which follows from the generic bipartite-POP result of Bean et al.
