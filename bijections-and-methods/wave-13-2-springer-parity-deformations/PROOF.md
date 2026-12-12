> **ID:** `Wave 13.2` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [Han–Kitaev–Zhang, arXiv:2408.12865, §7](https://arxiv.org/abs/2408.12865)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Retained: one pair of complementary label-count statistics on reverse-complement-fixed up-down permutations whose joint EGF is 1/(cos y − sin x), giving the two middle series of Han–Kitaev–Zhang's §7 question. The permutation-to-snake map is Chen–Li–Lin–Yan, arXiv:2501.00335, Thm 3.2; the first and fourth series are Josuat-Vergès's sign-change and record/cycle models on snakes. A later record (Z. He, Zenodo 10.5281/zenodo.25066098, created 10 Dec 2026, 18:27 UTC, after this collection's public release) also proves the joint EGF, with a different local operation. The n ≤ 7 replay mentioned at the end is not bundled.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-13-2.md)

---

# A direct statistic for the middle two Springer deformations

**Published method request.** [Han–Kitaev–Zhang (2024 preprint, revised
§7)](https://arxiv.org/html/2408.12865v2#S7) ask for statistics on
reverse-complement-fixed up-down permutations with the four given
Springer refinements. This draft gives one explicit bijection for
the two middle series

```math
\frac1{\cos t-\sin(qt)},\qquad \frac1{\cos(qt)-\sin t}.
```

It transports complementary letter counts from a two-type block model.

**Statement.** Let $`\mathcal R_n`$ be the up-down permutations $`\pi`$ of $`[2n]`$
($`\pi_1<\pi_2>\pi_3<\cdots`$) with $`\pi_{2n+1-i}=2n+1-\pi_i`$ for all $`i`$, so that
$`\sum_n\#\mathcal R_n t^n/n!=1/(\cos t-\sin t)`$ (Springer numbers; Han–Kitaev–Zhang,
Callan's conjecture). The construction below gives a bijection from $`\mathcal R_n`$ to
alternating sequences of A and B blocks on the label set $`[n]`$; with $`X(\pi)`$ the number of
labels in A blocks and $`Y(\pi)=n-X(\pi)`$ the number in B blocks,

```math
\sum_{n\ge0}\sum_{\pi\in\mathcal R_n}\frac{x^{X(\pi)}y^{Y(\pi)}}{n!}=\frac1{\cos y-\sin x},
```

so $`X`$ has distribution $`1/(\cos t-\sin qt)`$ and $`Y`$ has distribution
$`1/(\cos qt-\sin t)`$. The statistics are defined through the recursive bijection, not by a
closed description on $`\pi`$; whether that is the kind of "meaning" the source asks for is a
judgment.
The two other deformations have pre-existing sign-change and cycle
models on equinumerous signed objects; see the screening note. We
make no new priority claim about them.

Use T for the class of nonempty odd-length alternating words, E for
the class of even-length alternating words including empty, and B
for the nonempty part of E. Always take down-up orientation; take
the rank-complement of any up-down segment to normalize it.
Products are ordered factorizations on disjoint label sets, all
labels preserved, and all relabeling below is increasing unless
explicitly identified as rank complement. Use A for the class on
a nonempty label set L of alternating words on |L|+1 letters
where one extra distinguished rank, taken to be the greatest,
has no weight.

## Three explicit local encodings

1. **E E = 1 + T T, bijectively.** On an even-sized label set,
   cut an auxiliary down-up word of odd size at its maximum.
   The maximum must occupy an odd position (including the singleton
   case), so both subwords are even. The two sides can be
   reconstructed freely from the E factors by inserting an
   auxiliary maximum, reversing the orientation on the right
   whenever needed. For a nontrivial word, the minimum occupies
   an even position; cutting there produces two odd nonempty
   subwords, again freely reconstructible by inserting a minimum.
   Upon removing either extremum, identify the remaining labels
   in order with the original label set. This gives mutually
   inverse operations via the same auxiliary rank word. On a
   zero-sized set the two empty E factors map to the singleton
   empty object. In orientation terms the left subword always
   starts down; right of an odd-position cut it starts up, right
   of an even-position cut it starts down. Any segment of size
   0 or 1 requires no change.

2. **A = T(E+T), bijectively.** For |L| odd, the auxiliary word
   has even length and its maximum is in an odd position.
   The left subword is even and the right is odd. Swap them
   after normalizing orientation to get T E. For even |L|>0,
   the auxiliary word is odd and cutting at the maximum gives
   two even subwords. Use step 1 to turn the pair into T T.
   All constructions are reversible from the parity of the
   second output factor and inversion of the cut.

3. **T + A T = A + A B, bijectively.** The right side is
   A E. In A E use step 2 to separate its first T factor,
   leaving (E+T)E. The T E case becomes E T by exchanging
   the two factors. The E E case becomes empty or T T by
   step 1. Thus (E+T)E becomes 1+(E+T)T. Reattach the first
   T factor and in the nonempty branch invert step 2, producing
   T or A T. Invert this correspondence for the direction
   T + A T → A + A B.

## Streaming the local correspondence

An ordered list of T factors is in bijection with a sequence
(AB)* followed by an optional A. Read the list left to right.
At each step retain either no pending block or a single A.
Apply step 3 to the next T alone or the pending A followed by T.
An A output becomes the pending block. An AB output is emitted
and clears the pending block. After the last T output the
pending A, if any. This is not a rank-matching construction.

To invert, undo step 3 on the final pending A if present.
It returns a T and either a preceding pending A or none.
If it returns an A, keep undoing on that A; recovered T factors
are prepended to the recovered list. If it returns no A, undo
the last remaining emitted AB and resume. Each undoing recovers
a nonempty T, so the pending-label count strictly decreases
between visits to emitted blocks. This is exactly the reverse
of the streaming run.

## Map from the requested permutations

Relabel [2n] in order as $`-n,\ldots,-1,1,\ldots,n`$. Take
the first half of a reverse-complement-fixed up-down permutation,
reverse that half, and multiply its entries by $`(-1)^n`$.
The central comparison ensures the first entry is positive;
the other comparisons give a signed down-up word, or snake,
using each absolute value once. Reversing the operations and
then filling the second half by reverse negation is the inverse.

Split the snake at its sign changes. At an odd-index position
only a positive-to-negative sign change is possible; at an
even-index position only a negative-to-positive sign change
is possible. Thus all runs except the last have odd length,
and the last can have either parity. Their absolute-value
subwords are alternating; normalize orientations, determined
by sign and cumulative run length. An even-length final run
becomes the E factor. An odd-length final run is included in
the T list, leaving E empty. Conversely, when E is empty and
the list is nonempty its last T is the final run. The empty
pair represents the empty snake. This is a labeled bijection
to T* E.

Apply the streaming map to T*, retaining the E factor as an
optional initial B. The resulting block sequence has strictly
alternating A/B types, starts or ends with either type, and
is otherwise arbitrary. This is invertible by cutting off
the optional initial B, undoing the streaming map, then
rebuilding the snake.

Let x count letters in A blocks and y letters in B blocks.
As x and y mark actual label counts, the induced statistics
on the original permutation are nonnegative integers summing
to n. The one-block EGFs are
$`A(x)=\sec^2 x+\sec x\tan x-1=\sin x/(1-\sin x)`$ and
$`B(y)=\sec y-1=(1-\cos y)/\cos y`$.
The alternating block sequence has EGF

```math
\frac{(1+A(x))(1+B(y))}{1-A(x)B(y)}
=\frac{1}{\cos y-\sin x}.
```

Taking (x,y)=(qt,t) and (t,qt) gives the two exact deformations.
The construction is for every n, with the empty case explicit.
The generating functions were supplied by the authors; this
is a candidate new direct statistic, not a discovery of the
trigonometric series.

## The other two deformations on the same permutation class

These direct descriptions clarify scope, not priority claims.

* For $`1/(\cos t-q\sin t)`$, use the number of T blocks
  in the original sign-run encoding T*E above (count the final
  run only when it is odd). Since E has EGF sec t and T has
  EGF tan t, this explains the series on the requested class
  directly. The resulting polynomials have prior snake models.
* For $`(\cos t-\sin t)^{-q}`$, in the corresponding snake
  repeatedly remove the entry of largest absolute value and
  the suffix following it, counting one block each time.
  The prefix remains a snake on a smaller label set. For total
  size n+1 and a suffix of k entries, choose its absolute labels
  in $`\binom nk`$ ways and its signs/alternating order in
  $`2^k E_k`$ ways; the sign of the deleted extremum is forced by
  its position parity (+ at an odd position, − at an even one).
  The boundary comparisons then hold automatically. If W is
  the EGF with q counting deletions, this gives
  $`W'=q(\sec(2t)+\tan(2t))W,\ W(0)=1`$.
  The unweighted Springer EGF satisfies the same equation
  with q=1; thus $`W=(\cos t-\sin t)^{-q}`$. This simply weights
  the authors' unweighted extremum decomposition, and cycle
  models of the resulting polynomials were already known.

Finite replay verifies the nontrivial middle-deformation bijection
on 27,808 objects through n=7, including the empty snake: every
image is distinct, the inverse recovers the original, and the
coefficient counts agree with the displayed EGF.
(Verification campaign: this replay is not bundled with the entry and was not re-run; 27,808 is
$`\sum_{n\le7}S_n`$. The proof above does not depend on it.)

## Prior work and what is new

- **Source.** Han, Kitaev and Zhang, *Distribution of maxima and minima statistics on alternating permutations, Springer numbers, and avoidance of flat POPs*, J. Combin. Theory Ser. A 213 (2025) 106034, [arXiv:2408.12865](https://arxiv.org/abs/2408.12865), §7 (Concluding remarks), ask whether their interpretation of the Springer numbers by $`\mathcal R_n`$ can give the meaning of $`q`$ in $`1/(\cos t-q\sin t)`$, $`1/(\cos t-\sin qt)`$, $`1/(\cos qt-\sin t)`$ and $`(\cos t-\sin t)^{-q}`$; they note that the first appears in earlier work.
- **Snake map.** The correspondence between $`\mathcal R_n`$ and positive-first type B snakes (first half, reversed, signed) is Theorem 3.2 of S. Chen, Y. Li, Z. Lin and S. H. F. Yan, *Bijections around Springer numbers*, [arXiv:2501.00335](https://arxiv.org/abs/2501.00335) (2024), up to the down-up/up-down convention.
- **First and fourth series.** On snakes, the sign-change statistic gives $`\sec z/(1-t\tan z)`$ in M. Josuat-Vergès, *Enumeration of snakes and cycle-alternating permutations*, Australas. J. Combin. 60(3) (2014) 279–305, [arXiv:1011.0929](https://arxiv.org/abs/1011.0929), Theorem 3.4 and (38); $`(\cos z-t\sin z)^{-a}`$ with a cycle statistic is his (53) and Theorem 3.17. The extremum split is the unweighted decomposition of Han–Kitaev–Zhang. The tangent/secant identities in Steps 1–3 are classical (cuts at the maximum or minimum, André).
- **What is new.** The local encodings, the streaming map $`T^*\to(AB)^*(1+A)`$ and hence a single pair of complementary label counts realising both middle series. Searches of arXiv, Zenodo, OEIS and the web (December 2026; see the review report) found no earlier statistics for the middle two series. A later record, Z. He, *Complementary Springer statistics on reverse-complementary permutations*, Zenodo [10.5281/zenodo.25066098](https://doi.org/10.5281/zenodo.25066098) (created 10 Dec 2026, 18:27 UTC, after this collection's public release), proves the same joint generating function for complementary label counts on $`\mathcal R_n`$ by a different least-label operation and block decomposition, and also writes out the first and fourth statistics with the references above.

## Reproducibility

Computation role: none. The proof is bijective and generating-function based; no script is bundled (see the note above about the unbundled replay).
