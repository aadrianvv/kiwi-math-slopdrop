> **ID:** `Wave 41.8` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2025
> **Target / Source:** [MathOverflow 498913](https://mathoverflow.net/q/498913)
> **Verification Status:** 🟡 Partial Lean 4 coverage. The exact one-column reduction, both equivalences, the output-size bound, and the finite witness counts check. Polynomial-time machine modeling and the complexity-class closure steps are outside Lean. [Scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Retains C_=P-completeness for equality (distinguished from prior evaluation hardness; promised code equivalence unclaimed).
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened. The exact reduction is kernel-checked; the complexity-class claim is not; peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-41-8.md)

---

# Equality of binary linear-code weight enumerators is C_=P-complete

**Theorem.** Given two binary generator matrices, deciding equality of their Hamming weight enumerator polynomials is C_=P-complete under polynomial-time many-one reductions. Equality of their enumerator values at the fixed integer 2 is also C_=P-complete. The reductions output equal-length codes of equal dimension whose generator matrices differ by only one column. These results answer the main hardness question and the fixed-evaluation question of [JAN, MO498913](https://mathoverflow.net/questions/498913). They imply coNP-hardness under many-one reductions and NP-hardness under polynomial-time Turing reductions; they do not assert NP-hardness under many-one reductions or settle the separate code-equivalence promise question.

Here C_=P is the class of zero sets of GapP functions, equivalently languages given by equality of two #P functions.

## Statement and setup (added in the 2026-12 verification campaign)

**Source.** MathOverflow question 498913 (Aug 2025, unanswered as read on
2026-12-10) defines COMPARE: given binary linear codes $`V_0,V_1\subseteq\mathbb F_2^n`$,
decide whether $`\mathrm{wt}_{V_0}(x)=\mathrm{wt}_{V_1}(x)`$, where
$`\mathrm{wt}_V(x)=\sum_{j=0}^n a_jx^j`$ and $`a_j=\#\{v\in V:|v|=j\}`$. It asks
whether COMPARE is NP-hard (main question), and, as Q2, whether COMPARE($`\alpha`$)
(equality of $`\mathrm{wt}_{V_0}(\alpha)`$ and $`\mathrm{wt}_{V_1}(\alpha)`$) is NP-hard
for some $`\alpha\in\mathbb C`$. Its Q1 (deciding code equivalence under the promise of
equal weight enumerators) is not addressed here.

**Conventions.** A code is given by a generator matrix over $`\mathbb F_2`$ (rows
span the code; redundant rows allowed). For a code of length $`L`$ write
$`W_V(x)=\sum_{c\in V}x^{|c|}`$. A function $`f:\{0,1\}^*\to\mathbb N`$ is in #P if it
counts accepting paths of a polynomial-time nondeterministic machine; GapP is the
class of differences of two #P functions (Fenner–Fortnow–Kurtz 1994); a language $`A`$
is in C_=P if there is $`g\in`$ GapP with $`x\in A\iff g(x)=0`$, equivalently $`f,h\in`$ #P
with $`x\in A\iff f(x)=h(x)`$. Reductions are deterministic polynomial-time many-one.

**Theorem (precise form).** Let EQ-WE be the set of pairs of binary generator
matrices whose codes have equal weight enumerator polynomials, and EQ-WE(2) the set of
pairs with $`W_{V_0}(2)=W_{V_1}(2)`$. Both are C_=P-complete under polynomial-time
many-one reductions. The hardness reduction outputs two generator matrices with the
same number of rows (both of full row rank), the same length, differing in exactly one
column. *Consequences:* since coNP $`\subseteq`$ C_=P, both problems are coNP-hard under
many-one reductions, hence NP-hard under polynomial-time Turing reductions (one query,
negated answer). Whether they are NP-hard under many-one reductions is left open (it
would follow if NP $`\subseteq`$ C_=P, which is not known).

**Why EQ-#3SAT is C_=P-complete.** EQ-#3SAT $`=\{(F,G):\#\mathrm{SAT}(F)=\#\mathrm{SAT}(G)\}`$
for 3-CNF formulas is in C_=P since #SAT is in #P. If $`A\in`$ C_=P via $`f,h\in`$ #P,
the parsimonious Cook–Levin construction (one extra variable per gate, each forced by
the earlier ones) produces in polynomial time 3-CNFs $`F_x,G_x`$ with
$`\#\mathrm{SAT}(F_x)=f(x)`$ and $`\#\mathrm{SAT}(G_x)=h(x)`$, so
$`x\mapsto(F_x,G_x)`$ is a many-one reduction.

## Membership

For length L, all coefficients of a code's enumerator are nonnegative and at most (2^L). The integer (B=2^{L+1}) therefore distinguishes all such polynomials by their values at B, using the coefficients as base-B digits. Evaluation at B is a #P function: choose a message in a linear basis, and for its codeword of weight w allow ((L+1)w) free nondeterministic bits and constrain the other bits of a fixed ((L+1)L)-bit block to be zero. This gives (B^w) paths per word. For evaluation at 2 the same argument uses w free bits. Equality takes a difference of two #P functions.

*Details (verification campaign).* The machine first row-reduces the generator matrix
(deterministic polynomial time), so that messages over the resulting basis are in
bijection with codewords; then each codeword $`c`$ contributes exactly
$`2^{(L+1)|c|}=B^{|c|}`$ accepting paths, and the path count is $`W_V(B)`$. Since
$`0\le a_j\le|V|\le2^L<B`$, $`W_V(B)`$ determines all $`a_j`$ (base-$`B`$ digits), so
$`W_{V_0}=W_{V_1}`$ iff $`W_{V_0}(B)=W_{V_1}(B)`$ (pad the shorter length to the longer
one when computing $`B`$).

## A selector formula with exactly the desired two counts

The C_=P-complete source problem is equality of numbers of solutions of two 3-CNF formulas F and G; this follows directly from the definition and the parsimonious Cook–Levin reduction with unique gate-extension variables. Give the formulas disjoint variable sets and write a common formula H of width at most four with a selector z. At z=0, enforce F and set all inactive G-variables to 0; at z=1, enforce G and set all inactive F-variables to 0. For example use (z ∨ C) for F's clauses and (¬z ∨ C) for G's, with analogous clauses freezing unused variables. Then H's counts with z=0 and z=1 are exactly the two desired counts. Drop tautologies and repeated literals inside a clause. Gated empty clauses become unit clauses, so the remaining clause widths can be taken in 1,…,4.

## Binary columns that filter an unsatisfied clause

Use message bits consisting of H's variables, a homogenizing bit h, and one auxiliary bit y_j per clause. All columns below are **linear** Boolean forms on this message; no coordinate uses an affine constant. For a clause j involving k distinct variables write its satisfaction function (φ_j(u)) as its finite signed Walsh expansion
```text
2^k φ_j(u)=Σ_{S ⊆ [k]} c_{jS}(-1)^{XOR_{i ∈ S} u_i}.
```
The coefficients are integers, with (c_{j∅}=2^k-1) and every other coefficient equal to (1) or (-1), because exactly one input tuple falsifies the clause. For each S insert (|c_{jS}|) copies of the column (y_j ⊕ XOR_{i ∈ S} u_i), additionally XORing h if (c_{jS}<0). There are (m_j=2(2^k-1)) columns. When h=1, the difference between the number of ones at (y_j=1) and at (y_j=0) is exactly (2^k φ_j(u)). Indeed each column contributes (+1) or (-1) according to its value at (y_j=0); the h-shifts implement the coefficient signs. The two weights always sum to (m_j).

Thus, at h=1, the signed weight sum of the clause block over its auxiliary bit is exactly
```text
 Σ_{y_j=0,1} (-1)^{y_j}x^{weight_j(u,y_j)}
 = 0                              if φ_j(u) = 0,
 = x^(2^(k−1)−1) (1−x^(2^k))         if φ_j(u) = 1.
```
This is an identity of polynomials, not just an identity at a root of unity.

## Turn the signed filter into a difference of ordinary enumerators

Add columns consisting of h and, for every other message bit v, the pair (v,v ⊕ h). These force the base generator to be injective, while at h=1 their total weight is a fixed number (R) independent of all other bits. Put (s=z ⊕ XOR_j  y_j). Use the same base columns in both codes, and append s to the first and (s ⊕ h) to the second. These last columns agree at h=0, so all such contributions cancel. At h=1 their difference is (x^s-x^{1-s}=(1-x)(-1)^s). The independent sum over y then applies the preceding filter to every clause, and the sign of z subtracts one selector fibre from the other. We obtain exactly
```text
 W_0(x)-W_1(x)
  =(1-x)x^R
  Π_j [x^(2^(k_j−1)−1) (1−x^(2^k_j))]
  (#SAT(F) − #SAT(G)).
```

*Details (verification campaign).* (i) With $`a_0`$ the unique falsifying tuple of
clause $`j`$, $`c_{jS}=\sum_a\varphi_j(a)(-1)^{a\cdot S}=2^k[S=\emptyset]-(-1)^{a_0\cdot S}`$,
which gives the stated coefficients and $`m_j=\sum_S|c_{jS}|=2(2^k-1)`$; from
$`w_1-w_0=2^k\varphi_j`$ and $`w_0+w_1=m_j`$ one gets $`w_0=w_1=2^k-1`$ if
$`\varphi_j=0`$ and $`(w_0,w_1)=(2^{k-1}-1,\,3\cdot2^{k-1}-1)`$ if $`\varphi_j=1`$.
(ii) Every message bit other than $`h`$ appears as a column by itself, and so does
$`h`$, so both generator maps are injective and both codes have dimension equal to the
number of message bits. Messages with $`h=0`$ have the same weight in both codes, so
$`W_0-W_1=\sum_{h=1}x^{\mathrm{wt}'}(x^s-x^{1-s})`$, where $`\mathrm{wt}'`$ is the weight
on the common columns. At $`h=1`$ the base columns contribute
$`R=1+(\text{number of message bits other than }h)`$ and block $`j`$ contributes a weight
depending only on $`(u,y_j)`$. Since $`(-1)^s=(-1)^z\prod_j(-1)^{y_j}`$, summing over
$`y`$ factorises:
$`\sum_{u,y}(-1)^{s}x^{\mathrm{wt}'}=x^R\sum_u(-1)^{z}\prod_j\sum_{y_j}(-1)^{y_j}x^{\mathrm{wt}_j(u,y_j)}
=x^R\prod_jP_j(x)\sum_{u\models H}(-1)^{z}`$ with
$`P_j(x)=x^{2^{k_j-1}-1}(1-x^{2^{k_j}})`$, and $`\sum_{u\models H}(-1)^z=\#\mathrm{SAT}(F)-\#\mathrm{SAT}(G)`$
by the selector property. (iii) At $`x=2`$ the prefactor is
$`-2^R\prod_j2^{2^{k_j-1}-1}(1-2^{2^{k_j}})\ne0`$.

The prefactor is a nonzero polynomial and is also nonzero at x=2. The matrices have polynomial size (each clause contributes at most 30 columns). Thus the equivalence is a many-one reduction for both problems. Identical satisfiability counting across selector fibres is essential: simply evaluating a generic weight enumerator or recovering a coefficient would not give this decision reduction.

## Verification, prior art and scope

The [independent replay](checks/binary-weight-enumerator-equality.py) constructs explicit linear columns, enumerates codewords and verifies the whole polynomial identity for examples with distinct counts, equal positive counts and both counts zero, plus every local clause of width 1 through 4. Known hardness of computing weight enumerators, minimum distance, or code equivalence is not claimed as new. Related Boolean parity gadget techniques exist in counting and quantum-computation complexity, but searches for the exact code-comparison decision problem, its MO identifier, the counting class, and public proof repos did not locate this polynomial equality reduction. [TheoremDB's checked problem record](https://theoremdb.org/statements/P2928/) also distinguishes this question from known minimum-distance results. This is a bounded priority check, not external certification.

## Prior work and what is new

*(Section added in the 2026-12 verification campaign.)*

- **Counting classes.** C_=P is due to Simon (1975) and Wagner (1986); GapP and the
  closure facts used here are from Fenner, Fortnow and Kurtz, *Gap-definable counting
  classes*, J. Comput. System Sci. 48 (1994). The parsimonious Cook–Levin reduction
  and #P-completeness of #SAT go back to Valiant (1979). These are standard and are used
  only through the facts proved in the Statement section above.
- **Hardness of single enumerators.** Exact evaluation of a binary weight enumerator
  is GapP-hard under Turing reductions ($`\mathrm P^{\mathrm{WE}}=\mathrm P^{\mathrm{GapP}}`$;
  M. N. Vyalyi, [arXiv:cs/0304044](https://arxiv.org/abs/cs/0304044), abstract read);
  deciding the minimum distance is NP-hard (A. Vardy, IEEE Trans. Inf. Theory 43
  (1997) 1757–1766; not opened, cited for context, as in the MO question). These
  concern one code and do not give a many-one reduction to equality of two
  enumerators. Code equivalence (Petrank–Roth 1997) is a different problem; MO Q1 is
  not addressed.
- **Gadget.** Signed Walsh/Fourier expansions of clause indicators and parity
  "filters" are a standard device in counting complexity; the specific
  one-column comparison construction was not found in the literature.
- **Status of the question.** The MO question has no answer (read 2026-12-10), and
  TheoremDB record P2928 (snapshot 1 Aug 2026) lists it as open.
- **What this writeup adds.** A proof that equality of binary weight enumerators, and
  equality of their values at $`2`$, is C_=P-complete under many-one reductions, hence
  coNP-hard (many-one) and NP-hard (Turing). Classification: no earlier match found;
  NP-hardness under many-one reductions, as literally asked on MO and on TheoremDB,
  remains open.

## Reproducibility

The proof is a closed-form polynomial identity and uses no computation. Both scripts are
**SANITY-ONLY**: [`checks/binary-weight-enumerator-equality.py`](checks/binary-weight-enumerator-equality.py)
(bundled) checks the clause gadget on all 340 local assignments (widths 1–4, all sign
patterns) and the full identity on four hand-picked formula pairs;
[`checks/independent_random_instances.py`](checks/independent_random_instances.py)
(added 2026-12) re-implements the construction from this text and checks the identity
on 75 seeded random formula pairs. Commands and expected output:
[`checks/REPLAY.md`](checks/REPLAY.md).
