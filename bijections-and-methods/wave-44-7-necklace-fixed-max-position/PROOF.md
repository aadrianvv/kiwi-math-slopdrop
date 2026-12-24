> **ID:** `Wave 44.7` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2019
> **Target / Source:** [MathOverflow 326691](https://mathoverflow.net/q/326691)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay-necklace-max-position.py`](checks/replay-necklace-max-position.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-44-7.md)

---

# The maximum letter at position j of the least necklace rotation

Target: [MO 326691](https://mathoverflow.net/questions/326691/count-necklaces-with-fixed-substring), for 1≤j≤n, not ordinary cyclic substring occurrence. This note gives a direct finite matrix expression and a fixed-position asymptotic. Prior-ranking comparison is essential: the numerical counting function already follows from taking differences of ranks at prefix-cylinder endpoints in [Sawada–Williams](https://www.cis.uoguelph.ca/~sawada/papers/ranking.pdf). The explicit bounded-size matrix formula and growth constant below are the candidate contributions, not first computability of the count. Public [PR 87338](https://lefttosolve.com/p/mo-326691) covers four finite small parameter values, not the general question.

## Exact expression

For a length-j word p, let states be 0,…,j−1, representing the longest suffix equal to a proper prefix of p. In state s, the active matched-prefix lengths i are 0 and all i≤s for which the prefix of length i is a suffix of the prefix of length s. For each symbol a:
- Reject if a<p[i+1] for any active i (indices of p start at 1).
- For the strict version also reject if i=j−1 is active and a=p[j].
- Otherwise move to the largest i+1<j for an active i with a=p[i+1], or state 0 if no such i exists.

Let B_p and C_p be the j×j matrices whose (s,t) entries count the nonrejected symbols with destination t, for weak and strict variants respectively. For any positive integer d, tr(B_p^d) counts indexed d-letter words whose periodic repetition has every length-j factor ≥p. The strict analogue uses C_p. A rejection is detection of the first lexicographically smaller letter, or the end of an equality factor in the strict case. The periodic stream determines the state uniquely from the preceding j−1 letters. To check uniqueness even when d<j, traverse a closed labelled walk for j−1 steps: its state is now fixed by the letters rather than any initial prefix, since a surviving proper prefix has length at most j−1. Conversely an admissible periodic stream labels exactly one closed walk from its forced phase-zero state. Parallel edges count distinct symbols, not additional states.

The first j letters of the least length-n rotation equal the minimum circular length-j factor. Among words fixed by rotation through r positions, d=gcd(n,r) letters determine the whole word periodically. Burnside, with the two thresholds subtracted, gives the answer

```math
\frac{1}{n}\sum_{d\mid n}\varphi(n/d)
\sum_{p\in\{0,\ldots,k-1\}^{j},\ p_j=k-1}
\left(\mathrm{tr}(B_p^d)-\mathrm{tr}(C_p^d)\right).
```

The alphabet size k may be one (answer 1), and no construction enumerates words of length n. This uses k^(j−1) matrices of order j, so is most useful for j much smaller than n; generic rank algorithms remain competitive for j near n. The same formula works for any prescribed value at j.

## Exponential-error asymptotic for fixed j,k≥2

Put M=k−1 and p*=0^(j−1)M, the lex-smallest length-j prefix ending at M. Let λ be the unique positive root of

```math
x^j=(k-1)(x^{j-1}+\cdots+x)+1 .
```

Then the total above is λ^n/n+O(θ^n/n) for a θ<λ depending on fixed k,j.

Indeed sandwich the desired count between the necklace counts with minimum factor exactly p* and at least p*. The weak-threshold graph has states r=0,…,j−1 of the current zero-run length. There is one edge r→r+1 for r<j−1, k−1 edges r→0 for r<j−1, and one edge j−1→0 (only M). This graph is primitive by its loop at zero and strong connectivity; its Perron root solves the displayed equation by summing first returns to zero or expanding its companion-style determinant. Here λ>1 (the polynomial sign changes between 1 and k+1, and there is only one positive root). The strict threshold forbids the last return edge, so its spectral radius is strictly smaller by irreducible Perron–Frobenius comparison. Its root is also given by the shorter zero-run graph (an extra dead end has eigenvalue zero). Hence the two trace terms at d=n both have the same λ^n leading term in the weak-minus-strict comparison. All proper divisors d are at most n/2; their total normalized contribution is O(poly(n)λ^(n/2)), absorbed into O(θ^n/n) by increasing θ while keeping θ<λ. Thus even though many other prefixes can qualify, they collectively contribute exponentially less than p*. For j=1, only the all-M necklace qualifies. For k=2, λ is the usual j-step Fibonacci growth root.

More generally, for a prescribed nonzero symbol b≤k−1 the same argument with p*=0^(j−1)b gives j−1→0 multiplicity k−b rather than one. Its Perron polynomial is x^j−(k−1)(x^(j−1)+⋯+x)−(k−b); strict threshold lowers the last multiplicity by one. For j≥2 the same exponential-error form holds. For symbol zero at fixed j, subtract the other k−1 counts from the total necklace count. Thus the exact growth-rate hierarchy distinguishes every nonzero symbol.

## Prior work and what is new

The question is MathOverflow 326691 (2019); its comments reduce it to Lyndon words with $`k-1`$ at a given position and note that $`j=n`$ gives the prenecklaces of length $`n-1`$, but give no formula. The count is computable from necklace ranking: Sawada–Williams (practical ranking of necklaces and Lyndon words) and Kociumaka–Radoszewski–Rytter ([arXiv:1510.02637](https://arxiv.org/abs/1510.02637), ranking Lyndon words and necklaces in polynomial time), and the latter already counts the words of length $`n`$ having a rotation at most a given threshold word by counting walks in an automaton whose states are the prefixes of the threshold (their §4), a device close to the matrices $`B_p,C_p`$ here. For $`k=2,j=2`$ the count is OEIS A000358 (binary necklaces with no cyclic $`00`$). The Burnside step is standard. The lefttosolve page for the question records a formal proof of four small cases only.

What this note adds: the explicit formula as a Burnside sum of traces of $`j\times j`$ threshold matrices over the $`k^{j-1}`$ prefixes ending in the maximum letter, and the fixed-$`j`$ asymptotic $`\lambda^n/n+O(\theta^n/n)`$ ($`j,k\ge2`$) with the growth constant given by the displayed polynomial, together with its analogue for every nonzero prescribed letter. No earlier statement of either was found in the review's searches.

## Reproducibility

`python3 checks/replay-necklace-max-position.py` (Python 3, no packages, about 1.5 s) compares the trace formula with brute-force enumeration of necklaces for all positions $`j`$ and $`(k,n)`$ with $`k=1,n\le9`$; $`k=2,n\le9`$; $`k=3,n\le7`$; $`k=4,n\le5`$ (133 counts). This is a sanity check (`SANITY-ONLY`); the proof does not rely on it.
