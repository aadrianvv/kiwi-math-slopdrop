> **ID:** `Wave 11.B'` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Troyka, Permutation Patterns 2025, last slide](https://sites.cs.st-andrews.ac.uk/pp25/program/slides/troyka.pdf#page=34)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Descent-refined rationality for every finitely based proper Catalan-word class

**Exact source question:** [Troyka's 7 June 2025 Permutation Patterns
talk, last slide](https://sites.cs.st-andrews.ac.uk/pp25/program/slides/troyka.pdf#page=34)
asks whether the panel proof of univariate rationality can be adapted
to the bivariate generating function tracking descent number.
**Prior result:** the same talk (slides 29–33), attributed to Troyka
and Vatter, proves the univariate result for every nonempty finite
basis. This already answers the Baril–Mansour–Ramírez–Shattuck question
about univariate rationality. The present draft claims only the
refinement as a candidate contribution. Searches under the authors,
"descent number", "panel encoding", and "finitely based" located their
question and special small-pattern formulas, not the general refinement.

**Theorem.** For every nonempty finite set $`R`$ of nonempty classical
word patterns (repetitions allowed), the series

```math
\sum_{w\in\mathcal C(R)}x^{|w|}y^{\mathrm{des}(w)}
```

is rational. More generally one may jointly track the counts of
positions satisfying any fixed finite list of first-order formulas
in the original position order and in the order/equality of the
letters' heights. The same generating function can also track maximum
height and height of the last letter.

Use the positive convention, first letter 1 and every ascent of
size at most one. For a fixed forbidden $`p\in R`$ of length $`c`$,
every shift of $`(12\cdots c)^c`$ contains $`p`$: take its ith letter
from block i, at its standardized rank. Thus every avoider lies in
$`L_c^\infty`$ of [Albert–Brignall–Ruškuc–Vatter, §§5–6](https://arxiv.org/abs/1602.00672).
If c=1 only the empty Catalan word survives; otherwise apply their
injective panel encoding. The image of $`L_c^\infty`$ is regular by
Proposition 6.3. We may use this larger image and enforce the first-letter
condition below. Recall these facts about the encoding:
- Each actual letter appears once in an encoded word $`P_0\#\cdots P_{m-1}\#`$. Its original value is the panel index $`j`$ plus the
underlying letter value $`h`$ in $`P_j`$. Here $`1\le h<c`$.
The number of panels is the original maximum value $`m`$.
- A panel has fewer than c left arrows and fewer than c right arrows.
Each left arrow of $`P_{j+1}`$ matches the right arrow of the same
rank in $`P_j`$; a single letter can carry both arrows.
- For reconstruction from high panels to low panels, the current
remainder has its left arrows precisely at the left-decorated
positions of the highest panel not yet merged into the preceding
one (i.e. left decorations of $`P_{j+1}`$ when merging into $`P_j`$).
Split it immediately before those arrows. The initial (possibly empty)
piece goes before $`P_j`$; piece i starting at the ith left arrow
goes immediately after the ith right arrow of $`P_j`$. Left arrows
from the remainder and right arrows from $`P_j`$ cease to serve
as glue at this step. Left arrows from $`P_j`$ remain.
This is the inverse split map on p. 15 of ABRV's author PDF.
Value increments in decoding are immaterial here: original values
are given by the offset rule above.

## New ingredient: regular predicates for any fixed marked positions

A mark is an extra color on a panel token. For a fixed number of
distinct named marks, require each to appear exactly once. When
checking predicates that permit coincidence, allow a token to
carry any subset of the fixed names. The following two binary
predicates on the decoded word are regular tests on marked strings:

1. **Numerical order.** For marked letters in respective panels $`i,j`$
of types $`h,h'`$, compare $`i+h`$ with $`j+h'`$. A scan counts the
separators between them, capped at c, and remembers the two types
and their panel order. Once the separation is ≥ c the panel order
alone suffices. Otherwise the bounded exact separation and types
give the result, including equality.

2. **Original position order.** Scan from the highest panel downward.
In the remainder keep only all named marks and the left arrows
(including coincident marks on an arrow). This is a bounded word:
at most $`c-1`$ left-arrow tokens and at most the fixed number of
named marks. For the next panel store only named marks and both
kinds of arrows, in their panel order; again the size is bounded.
Perform the same split-and-insert rule above on those shortened
lists, then discard any token that lost its last relevant
decoration. This gives exactly the new remainder's filtered
order, by induction: deleted tokens never marked a cut, attachment
site or name, and removing them does not permute the other tokens.
Thus the state after the first panel contains the names in
their original order. Reverse reading does not change regularity.

The unary predicate "value 1" is also regular (panel 0, type 1).
Mark tests are closed under Boolean operations and quantification
over a token: quantification is projection of an extra name, with
the valid-encoding and exact-mark-occurrence conditions enforced.
In particular one can enforce "the first original position has
value 1" and exclude every occurrence of each $`p\in R`$, by naming
the finitely many positions and testing order and standardization.
Thus this argument does not assume the restrictions imply a
fixed bound on actual heights or on the gaps between witness heights.

## Descent weights without overcounting

Annotate each token with a bit D. In the reconstructed order,
$`\mathrm{Succ}(a,b)`$ means $`a<b`$ and there is no position
strictly between them. The universally quantified condition

```math
D(a)\ \Longleftrightarrow\
\exists b\,(\mathrm{Succ}(a,b)\land \mathrm{value}(a)>
\mathrm{value}(b))
```

is a regular check by the marked tests and closure operations.
For each valid unannotated encoding exactly one annotation passes.
The same reasoning applies to any fixed finite list of unary
first-order predicates.

Choose a deterministic automaton for the accepted annotated strings.
Token weights are $`x`$ and $`xy`$ for descent bit 0 and 1,
respectively, while $`\#`$ has weight 1. Accepted paths are counted
once. After trimming the automaton, there is no cycle using only
$`\#`$: pumping one would leave size fixed and make the number of
panels unbounded, whereas valid Catalan words of size n have maximum
height $`m\le n`$. Thus the constant-in-x transition matrix is
nilpotent; the finite path-sum matrix inverse gives a rational
function in $`x,y`$, including the empty word separately.

For maximum height give each $`\#`$ an extra factor $`z`$. To track
last-letter height, first annotate the unique token which is last in
the original order, a regular predicate. Give each separator before
that token a factor $`t`$, and give that token the factor $`t^h`$ for
its underlying type $`h`$. This weighs it by $`t^{j+h}`$, as needed.
Separator weights can be chosen by extending the finite state with
whether that unique token has passed. The nilpotence argument and
single count still apply. In the zero-based convention the two
nonempty height statistics drop by one, so divide their two weights
once on the nonempty contribution.

**What is and isn't claimed.** This is a constructive finite-state
proof covering all finite nonempty forbidden sets, not just small
patterns or bounded heights. It makes no claim about arbitrary WQO
subclasses with infinite bases, an effective small degree bound, or
the separate pattern extremality conjecture on the same slide.
