> **ID:** `Wave 60.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2013
> **Target / Source:** [OEIS A226077 / TheoremDB P2458](https://oeis.org/A226077)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** The statement is not new: OEIS A226077 has asserted the permutation property in a comment, without proof or reference, since 26 May 2013 (R. Zumkeller; inverse A226093). This entry supplies a written proof, with the stronger finite-test-set statement, beyond the OEIS / TheoremDB numerical evidence.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-60-2.md)

---

# The greedy one-common-bit sequence is a permutation

**Target:** [TheoremDB P2458](https://theoremdb.org/statements/P2458/), the 2013 sequence [OEIS A226077](https://oeis.org/A226077). Start at $`1`$ and at each step choose the least unused positive integer sharing exactly one binary $`1`$-bit with the current term. (Precisely: $`a_1=1`$ and $`a_{n+1}`$ is the least positive integer not in $`\{a_1,\dots,a_n\}`$ whose binary support meets that of $`a_n`$ in exactly one position; bits are the positions $`0,1,2,\dots`$ of the binary expansion.) **Every positive integer occurs.** In fact, for every nonempty finite set $`S`$ of bit positions, infinitely many terms have exactly one bit in $`S`$.

Call an integer a *test* for a state if it shares exactly one $`1`$-bit with that state. Greedy choice gives an elementary forcing principle: **an omitted integer can be a test for only finitely many terms**. Each successful test would force the next term to be smaller than the omitted integer, and those smaller terms cannot repeat. The sequence runs forever, because adjoining a fresh high bit to a chosen bit of the current term gives infinitely many possible successors before exclusions.

## 1. Every bit recurs infinitely often

Suppose bit $`e`$ appears only finitely often and bit $`b`$ appears infinitely often. Choose $`r`$ distinct from them and beyond all bits in the finitely many terms containing $`e`$. Both the pair $`\{e,r\}`$ and triple $`\{e,b,r\}`$ are then omitted. Eventually $`e`$ is absent and the triple is no longer a test. Any sufficiently late term containing $`b`$ must therefore contain $`r`$, so $`r`$ recurs infinitely often. But then the omitted pair $`\{e,r\}`$ is a test infinitely often, a contradiction.

Thus if any bit is finite, all bits are finite. In that case the least bit $`h`$ of a current term tends to infinity. For sufficiently late terms, bit $`0`$ is absent and $`\{0,h\}`$ was never used (all terms that ever contain bit $`0`$ are bounded). This pair is eligible, so the successor is at most $`2^h+1`$. The only integers of that size or smaller sharing a bit with the term are $`2^h`$ and $`2^h+1`$. If the singleton $`2^h`$ is picked, its next successor is forced to be $`2^h+1`$, as the singleton has just been used. Either way bit $`0`$ reappears, a contradiction.

## 2. Every finite nonempty test set is hit infinitely often

Suppose only finitely many terms have exactly one bit in $`S`$, and fix $`i\in S`$. Choose $`B>i`$ and larger than every bit of $`S`$ and every bit of the finitely many terms having exactly one bit in $`S`$. For each $`r\ge B`$, the pair $`\{i,r\}`$ is omitted, since its intersection with $`S`$ is exactly $`\{i\}`$. By forcing, the indicators of $`r`$ and $`i`$ agree eventually (for each fixed $`r`$ separately). The same holds for any other $`s\in S`$, using $`\{s,B\}`$, so all bits of $`S`$ agree eventually.

For each bit $`e<B`$ outside $`S`$, the triple $`\{i,e,B\}`$ is also omitted. Since $`i`$ and $`B`$ agree eventually, testing against this triple shows that $`e=1`$ and $`i=0`$ cannot occur sufficiently late. There are finitely many $`e<B`$. We can therefore choose one time after which:
- $`i,B,B+1,B+2`$ agree;
- if $`i`$ is absent, all bits below $`B`$ are absent.

This uses eventual agreement only for finitely many fixed positions.

There cannot be a transition from a late term $`x`$ lacking $`i`$ to a term $`y`$ containing $`i`$. To see this, let $`h`$ be the least bit of $`x`$; then $`h\ge B+3`$. The omitted pair $`\{i,h\}`$ is eligible, so $`y\le 2^h+2^i`$. But if $`y`$ contains $`i`$, it also contains $`B`$. It must share a bit with $`x`$, all of whose bits are at least $`h`$. This would give $`y\ge 2^h+2^B>2^h+2^i`$, impossible. Because $`i`$ recurs infinitely often by Step 1, every sufficiently late term must now contain $`i`$, and hence at least the three distinct bits $`B,B+1,B+2`$.

Finally, the infinite distinct sequence has infinitely many bit-length records. If a record first uses highest bit $`j`$, let $`k`$ be the least bit of its predecessor. The pair $`\{j,k\}`$ is unused because no earlier term has any bit at or above $`j`$, and it is eligible. Conversely any eligible term with highest bit $`j`$ is at least $`2^j+2^k`$. Hence the record itself is exactly that pair, containing just two bits. This contradicts the conclusion about late terms.

Taking $`S`$ to be the binary support of an allegedly omitted integer contradicts the forcing principle, proving surjectivity. Injectivity is built into the rule. All arguments work for any positive starting term (or any finite set of pre-used terms, with surjectivity onto the remaining terms). No finite search is needed for the proof.

## Prior work and what is new

The permutation property is not a new statement. The OEIS entry ([A226077](https://oeis.org/A226077), submitted by Paul Tek, 25 May 2013) carries the comment "Permutation of the natural numbers with inverse A226093", signed Reinhard Zumkeller, 26 May 2013, and the sequence is listed in the OEIS index of permutations of the natural numbers; [A226093](https://oeis.org/A226093) is defined as the inverse permutation. The comment is stated as fact, with no proof, reference or link to one in either entry (re-read on 11 December 2026). [TheoremDB P2458](https://theoremdb.org/statements/P2458/) (snapshot of 24 July 2026) lists surjectivity as open, with the infinitude of the sequence proved and the first million terms covering 1 to 523,262; it notes that the short surjectivity argument for the disjoint-support analogue [A109812](https://oeis.org/A109812) does not carry over. What this entry adds is a written proof, together with the stronger statement on finite test sets and the remark on arbitrary starting terms. Searches of arXiv, Zenodo, OEIS and the web (December 2026; see the review report) found no earlier proof. It should be cited as a proof of a recorded OEIS assertion, not as the resolution of a question the OEIS presents as open.

## Reproducibility

Computation role: none. The proof uses no computation and no script is bundled.
