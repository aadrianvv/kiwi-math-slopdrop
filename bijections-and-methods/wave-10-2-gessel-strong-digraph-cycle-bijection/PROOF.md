> **ID:** `Wave 10.2` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [Archer–Gessel–Graves–Liang, after Cor. 13](https://arxiv.org/abs/1909.01550)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_strong_digraph_bijection.py`](checks/replay_strong_digraph_bijection.py), [`checks/replay_strong_digraph_cycles.py`](checks/replay_strong_digraph_cycles.py), [`checks/replay_strong_digraph_weighted_bijection.py`](checks/replay_strong_digraph_weighted_bijection.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Analytic identity and descent-refined version are prior; retained contribution is the unweighted constructive signed cancellation.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# An involution-principle bijection for strong digraphs and cycles of tournaments

Candidate Wave 10. [Archer–Gessel–Graves–Liang (2019/2020),
Corollary 13](https://arxiv.org/abs/1909.01550) prove the
enumerative identity and ask for its combinatorial interpretation.
[Gessel's 2021/2022 interview, question (2)](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)
repeats the request. This draft gives an explicit constructive
bijection by following finite alternating paths. The identity
itself and strong-tournament component decomposition are prior.

**Theorem.** On any finite nonempty linearly ordered label set,
strong loopless digraphs (allowing both opposite arcs on a pair)
are in label-preserving bijection with cyclically ordered blocks,
each carrying a strong tournament and an independent bit on
every unordered pair internal to the block. The cycle order is
up to rotation, not reversal. The one-vertex digraph/tournament
is strong. This is the unweighted problem in the interview,
not the descent-refined identity.

## Constructive signed calculus

A signed class gives every object a sign $`+1`$ or $`-1`$.
By a signed equivalence $`A\simeq B`$ we mean a specified
fixed-point-free pairing of opposite signs on the formal signed
difference $`A-B`$, for each finite label set separately.
For entirely positive $`A`$ and $`B`$, this is an ordinary
bijection. Products here are labeled: choose a split of the
label set and form an object in each factor.

Two sign-reversing partial involutions on a common signed set,
with fixed sets $`A,B`$, give $`A\simeq B`$: follow their
alternating edges from a fixed point of one to the next
endpoint. If endpoints are in the same fixed set their
original signs differ (odd-length path), while endpoints in
opposite fixed sets have the same original sign (even length);
these are exactly opposite signs on $`A-B`$. If a vertex is
fixed by both, join its two distinguished endpoint copies by
a zero-length path. The path terminates because each state
has at most one edge of each type and an endpoint cannot be
in an alternating cycle. Composing signed equivalences is
also constructive: glue the two copies of the shared class
by identity matchings and follow alternating paths; each
identity edge joins opposite signs because the two copies
have opposite signs. An equivalence on one factor gives an
equivalence on either product, keeping the other factor,
the split and any extra pair bits fixed. A pointing operation
commutes with these equivalences by carrying the marked label
along unchanged. These rules prescribe algorithms, not
comparisons by cardinality.

## The graphic product

Write $`D`$ for all loopless digraphs, $`S`$ for strong ones,
$`T`$ for the decorated strong tournaments, $`1`$ for the single
empty object. Write $`\star`$ for the labeled product that
also gives one bit to each unordered pair meeting both factors.
It is associative: an iterated product gives exactly one bit
between each pair of labels in different factors. All other
products in this proof are ordinary labeled products.

The class $`D`$ bijects with all tournaments decorated by one
bit on each pair: for $`i<j`$, use the presence of $`i\to j`$
as the orientation bit (orient $`i\to j`$ when present and
$`j\to i`$ otherwise), and use the presence of $`j\to i`$ as
the decoration. This encoding and its inverse are independent
on every pair. A tournament has a unique linear order of
its strongly connected components, because its condensation
is an acyclic tournament. Thus $`D`$ is the class of sequences
of $`T`$ under the $`\star`$ product: the orientations of
all cross-component edges are forced forward, leaving the
cross-component decoration bits free.

Set $`K=\mathrm{SET}(-S)`$ under the **ordinary** labeled
product, so only the number of components supplies its sign.
Two explicit involutions on

```math
(1-T)\star D\star K
```

give $`\boxed{K\simeq 1-T}`$.

* **Left involution:** On $`(1-T)\star D`$, encode the middle
  digraph as a decorated tournament. If the optional negative
  leading $`T`$ exists, concatenate it to the front of the
  ordered components of that tournament (cross decoration
  bits are supplied by $`\star`$) and remove the mark of
  being an optional leading component. Conversely, if only
  the middle factor exists and is nonempty, remove and mark
  the first decorated strong component as the negative
  leading $`T`$. The combined tournament and its bits do not
  change. This fixes precisely objects whose first two
  factors are empty, leaving $`K`$.
* **Right involution:** On $`D\star K`$, interpret the
  $`\star`$ bits as arcs from the marked $`K`$-components to
  the unmarked $`D`$-vertices, with no reverse arcs and
  no arcs between different marked components. This gives
  an arbitrary digraph with any subset of its source strong
  components marked. The inverse recovers $`D`$, the marked
  components and all bits. In a nonempty whole digraph take
  the source component which contains the least label among
  all source components and toggle its marked status.
  This changes sign, preserves the underlying digraph and
  the chosen component, and fixes precisely when the last
  two factors are empty, leaving $`1-T`$.

Both rules leave the pairs of bits to the untouched factor
unchanged. Apply the alternating-path construction above.

## From marked strong digraphs to cycles

Let a bullet denote a distinguished vertex. Point the
equivalence $`K\simeq1-T`$. Pointing $`K`$ singles out its
marked strong component, giving $`K^\bullet=-S^\bullet K`$
by a label-preserving bijection (the minus is the sign of
the distinguished component). Pointing $`1-T`$ gives
$`-T^\bullet`$. Reverse the signs, and then use $`K\simeq1-T`$
on the unmarked factor:

```math
S^\bullet K\simeq T^\bullet,\qquad
S^\bullet(1-T)\simeq T^\bullet .
```

Multiply this last equivalence by $`\mathrm{SEQ}(T)`$
under the ordinary product. The factor
$`(1-T)\mathrm{SEQ}(T)`$ has a sign-reversing involution
toggling the leading optional negative $`T`$ with the head
of the sequence, with the empty object as its only survivor.
Composing the specified equivalences gives

```math
S^\bullet \simeq T^\bullet\mathrm{SEQ}(T).
```

Both sides now consist entirely of positive objects, so the
composition gives an ordinary bijection. The right side
is precisely a cycle of decorated strong tournament blocks
with a distinguished label: start the cycle at the block
containing that label, and read the remaining blocks in the
given order. To get the desired unpointed algorithm, choose
the least label as distinguished on both sides and then
forget the mark. All steps preserve the chosen label, so
this restriction is again a bijection. The empty label set
has neither a nonempty strong digraph nor a nonempty
cycle, and can be handled separately.

This construction does not use a generating-function coefficient
comparison to pair the classes. To run it, use the stored
factorization data, alternate the specified local rules,
and undo them for the inverse. The source's refined
descents-and-edges statistic is not asserted here.
