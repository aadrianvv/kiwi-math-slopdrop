> **ID:** `Wave 44.7` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2019
> **Target / Source:** [MathOverflow 326691](https://mathoverflow.net/q/326691)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay-necklace-max-position.py`](checks/replay-necklace-max-position.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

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
