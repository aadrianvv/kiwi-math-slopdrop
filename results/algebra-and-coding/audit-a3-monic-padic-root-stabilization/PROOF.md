> **ID:** `Audit A3` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [MathOverflow 515610 Q2](https://mathoverflow.net/q/515610)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Retains sharp Q2 iff threshold only (MO 515610 thread has broader stabilization, p >= d, and recursions; Questions 1 and 3 unclaimed). Line-9 sentence splice typo repaired. The source is an unanswered, AI-assisted MathOverflow question (asker's own disclosure), not an established open problem.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; Q2 checked in Lean.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/audit-a3.md)

---

# Sharp periodicity onset for monic polynomial root counts modulo prime powers

**Theorem.** For every prime p, degree d≥1, and integer k≥0, the
maximum M_d(k) of the number of roots modulo p^k of a monic degree-d
integer polynomial satisfies M_d(k+d)=p^(d−1)M_d(k) if and only if
k≥κ_d:=v_p((d−1)!). This is the entire conjecture in
[MathOverflow 515610, Question 2](https://mathoverflow.net/q/515610).

**Source note.** The target is a recent MathOverflow question, not an established open problem. Its asker discloses AI assistance in formulating it and bases the conjecture on computed values for p=2 and d=3,4,5. As read on 9 December 2026 the question had score 0, no answers, and a comment voting to close it. The theorem and proof below do not depend on that; the note is here so the weight of the target is not overstated.

## Statement and notation (added in the 2026-12 verification campaign)

**Source.** MathOverflow 515610, *Maximum number of roots of a monic degree-d
polynomial modulo p^k*. For a prime $`p`$ it defines
$`M_d(k)=\max_f\#\{x\bmod p^k: f(x)\equiv0\pmod{p^k}\}`$ over monic $`f\in\mathbb Z[x]`$ of
degree $`d`$ (so $`M_d(0)=1`$), and states the **Conjecture**: for all $`p,d`$,
$`M_d(k+d)=p^{d-1}M_d(k)`$ holds exactly when $`k\ge\kappa:=v_p((d-1)!)`$. Its second
question is "Can the conjecture be proved?". The first question (is $`M_d(k)`$ known /
closed form for $`p\ge d`$) and the third (a cleaner formulation, e.g. via
$`p`$-orderings) are not addressed.

**Theorem (precise form).** For every prime $`p`$, every integer $`d\ge1`$ and every
integer $`k\ge0`$: $`M_d(k+d)=p^{d-1}M_d(k)`$ if and only if $`k\ge\kappa_d:=v_p((d-1)!)`$.

**Notation.** $`v_p`$ is the $`p`$-adic valuation and $`\mu`$ the Haar probability measure
on $`\mathbb Z_p`$. For monic $`f\in\mathbb Z_p[x]`$ of degree $`d`$ and $`t\ge0`$ the *good
set* of $`f`$ at precision $`t`$ is $`\{x\in\mathbb Z_p: v_p(f(x))\ge t\}`$; it is a union
of residue classes mod $`p^t`$, so its measure is $`p^{-t}`$ times the number of roots of
$`f`$ mod $`p^t`$. Hence $`m_d(t):=M_d(t)/p^t`$ is the largest measure of a good set at
precision $`t`$ (monic $`f\in\mathbb Z_p[x]`$ may be replaced by a monic integer
polynomial congruent mod $`p^t`$). The claim $`M_d(k+d)=p^{d-1}M_d(k)`$ is equivalent to
$`m_d(k+d)=m_d(k)/p`$. A *split* of $`d`$ is a partition $`d=a_1+\dots+a_s`$ into
$`s\le p`$ positive parts; the *one-part split* is $`s=1`$, the others are *proper*.
$`s(n)`$ is the binary digit sum, so $`v_2(n!)=n-s(n)`$.

## Proof

Let m_d(t)=M_d(t)/p^t for t≥0, extended as 1 for t≤0. As t rises, congruence sets are nested in Z_p; hence the optimal measure is nonincreasing. A maximizing polynomial can be assumed split: in a finite splitting extension of
Q_p, replace each algebraic root by an integer representative modulo
p^t at maximal valuation-distance closeness to that root. For any
representative x, this replacement has valuation of its difference
from x at least the old one by ultrametricity. The root set cannot
shrink. Grouping the resulting roots by residue modulo p, and scaling
each nonempty group, gives exactly the source recurrence
m_d(t)=p^(-1) max Σ m_a(t−a), over partitions of d into at most p
positive parts a, for t>0. Empty residue classes have no zeros.
Also m_d(t)=1 iff t≤v_p(d!). Sufficiency follows from the falling
factorial on d consecutive integers; necessity follows by taking
the d-th finite difference of a monic polynomial at 0,1,…,d.

We will use two independent bounds:
* If t>v_p((L−1)!), then m_d(t)≤d/L. Otherwise a translated block
  of L consecutive integers has more than d roots, by averaging
  over all translations modulo p^t. Interpolate on any d+1 such
  integer nodes. At a node with position i in the block, the
  valuation of its interpolation denominator is at most that of
  i!(L−1−i)!, hence at most v_p((L−1)!). Consequently all terms
  of the interpolation formula for the leading coefficient are
  divisible by p in Z_p, a contradiction. Distinct nodes are
  distinct as integers even if residues coincide.
* For degrees e,q and k≥0, and any split-polynomial good set of
  mass A at precision ≥k in degree e, take an independently
  optimizing degree-q polynomial at precision k. Uniformly
  translate its roots mod p^k. The expected measure of its good
  points outside the first good set is (1−A)m_q(k), while every
  point of either good set is good for the product mod p^k.
  Thus m_(e+q)(k)≥A+(1−A)m_q(k). This is an existence argument
  by averaging; there is no assumption that the two sets pack.

*Details (verification campaign).* Split reduction: if $`f=\prod(x-\alpha_i)`$ over a
finite extension and $`a_i\in\mathbb Z_p`$ maximises $`v(a_i-\alpha_i)`$ (the maximum
exists: it is $`+\infty`$ if $`\alpha_i\in\mathbb Z_p`$, and otherwise the values lie in
$`\frac1e\mathbb Z`$ and are bounded because $`\mathbb Z_p`$ is closed), then for every
$`x\in\mathbb Z_p`$, $`v(\alpha_i-a_i)\ge v(\alpha_i-x)`$, so
$`v(x-a_i)\ge\min(v(x-\alpha_i),v(\alpha_i-a_i))=v(x-\alpha_i)`$, and the good set of
$`\prod(x-a_i)`$ contains that of $`f`$. Recurrence: for $`x=i+py`$ the factors with
$`a_j\equiv i`$ contribute $`a+v(g_i(y))`$, where $`a`$ is their number and $`g_i`$ is
monic of degree $`a`$ with roots $`(a_j-i)/p`$, and the other factors are units; so the
class $`i`$ contributes $`p^{-1}m_a(t-a)`$ at best, independently for each class, and
classes containing no $`a_j`$ contribute nothing for $`t>0`$.

Proceed by induction on d; degree one is immediate. Fix k≥κ_d.
The one-part split at t=k+d contributes m_d(k) to the sum in the
recurrence, so m_d(k+d)≥m_d(k)/p, with equality iff every proper
split has sum Σ m_a(k+d−a) at most m_d(k); we prove the latter.
If each part a has k+d−a≥κ_a+a, take the optimal degree-a set
at precision k+d−2a and put all its roots in a prescribed first
residue class (x→p x+i); the concentration has mass exactly
m_a(k+d−a) by the inductive period. Designate distinct residues
to the various parts. Their product is monic of degree d, and
the sum of those disjoint masses is good at precision k, because
each original individual precision k+d−a is ≥k. The hypothesis
is automatic for a≤d/2 since κ_d≥κ_a, so the remaining split
has a unique exceptional part e>d/2 with k+q<κ_e+e, where q=d−e.

Group the other parts into total degree q. By the recurrence at
precision k+d in degree q, their contribution is at most
p m_q(k+d)=m_q(k+e), the identity by induction since k+e≥κ_q.
So it suffices to show m_d(k)≥A+m_q(k+e), where A=m_e(k+q).
Apply the translated-product bound above. The consecutive-block
bound with L=d at precision k+q gives A≤e/d, since q>0.
It thus suffices to show
    m_q(k+e)/m_q(k) ≤ q/d.                                  (∗)
Write j=floor(e/q). By lower-degree periodicity and monotonicity,
the ratio is at most p^(−j). For p≥3, or if e≥2q, this suffices:
p^j≥j+2>e/q+1, in these ranges. Only p=2 and q<e<2q remain.

For this exceptional binary range put b=2q−e, and let s(n) denote
the count of ones in the binary expansion. Let S=s(d−1).
The exceptional inequalities κ_d≤k<κ_e+e−q give
     k≥3q−b−1−S,   k<3q−2b−1−s(e−1),
hence b<S−s(e−1) and b≤S−2. Put r=k−q. The upper bound on k
and binary digit-sum subadditivity imply
s(q−1)=s(2(q−1))=s((e−1)+(b−1))≤s(e−1)+s(b−1), hence r≤κ_q+q. The lower bound gives r−b≥2q−3S+3.
(Details: the upper bound gives r≤2q−2b−2−s(e−1), and
s(q−1)≤s(e−1)+s(b−1)≤s(e−1)+b−1 gives 2q−2b−2−s(e−1)≤2q−1−s(q−1)=κ_q+q.
The lower bound gives r−b≥2q−2b−1−S, and b≤S−2 gives r−b≥2q−3S+3.)

For q≥64 put L=ceil(3q/2). Then r−b≥L: indeed for
64·2^h≤q<128·2^h we have S≤9+h, and q/2≥32·2^h≥3(9+h).
So r−b≥κ_q, and r−b>v_2((L−1)!). The same two conditions
hold in 25 of the 29 exceptional triples with q<64, by exact
integer evaluation in the accompanying checker. In all cases
where these conditions hold, lower-degree periods give
    m_q(k+e)/m_q(k) = m_q(r−b)/(4 m_q(r)).
(Indeed k+e=(r−b)+3q and k=r+q with r≥r−b≥κ_q, so the degree-q period
gives m_q(k+e)=m_q(r−b)/8 and m_q(k)=m_q(r)/2.)
The numerator is at most q/L≤2/3 by the block bound. The
denominator's m_q(r) is at least 1/2 by monotonicity and
m_q(κ_q+q)=1/2 (lower-degree period and saturation). Consequently
the ratio is at most 1/3<q/d. The last four triples directly obey
(∗) from the exact rational binary recurrence, independently
replayable with verify-monic-sharp-onset.py:
    (q,e,k)     ratio    q/d
    (3,5,4)     5/16    3/8
    (5,9,10)    3/10    5/14
    (11,21,26)  35/138  11/32
    (11,21,27)  23/86   11/32
This completes the comparison and proves m_d(k+d)=m_d(k)/p.

For 0≤k<κ_d, the degree-d set is saturated at k. At precision
k+d, the (d−1,1) split contributes 1 plus a positive quantity,
since its larger child is saturated at k+1≤v_p((d−1)!).
Thus m_d(k+d)>1/p=m_d(k)/p, proving necessity.

This is a candidate proof of the original exact statement, not an
onset bound or a computer sweep of the conjecture. The only finite
bridge evaluates the exact lower-degree recurrence for four cases.
Priority checking remains separate.

## Prior work and what is new

*(Section added in the 2026-12 verification campaign.)*

- **From the source question (MO 515610, asker's own statements, not claimed here).**
  The reduction to split polynomials with roots in $`\mathbb Z_p`$, the residue-class
  recurrence for $`m_d`$, the saturation criterion $`M_d(k)=p^k\iff k\le v_p(d!)`$, the
  case $`p\ge d`$ of the periodicity, the weaker onset
  $`k\ge(d-1)^2+d(d-1)\log_pd`$, the data for $`p=2`$, $`d=3,4,5`$, and the conjecture
  itself. The question records a brute-force check of the recurrence in 19 small cases.
- **Classical.** That the falling factorial $`x(x-1)\cdots(x-d+1)`$ is divisible by
  $`d!`$ at every integer, and that the $`d`$-th finite difference of a monic degree-$`d`$
  polynomial is $`d!`$, are classical (fixed divisors of integer-valued polynomials;
  see e.g. M. Bhargava, *The factorial function and generalizations*, Amer. Math.
  Monthly 107 (2000) 783–799 — not opened in this review; both facts are proved
  inline above). The consecutive-block bound is an application of Lagrange
  interpolation for the leading coefficient.
- **Searches.** No earlier determination of $`M_d(k)`$ or of the exact onset was found
  (arXiv full-text and abstract searches, MathOverflow/MSE searches, OEIS for the three
  data rows in the question — no OEIS match; queries in the review report). Upper bounds
  for the number of roots of a *given* polynomial mod $`p^k`$ (Stewart; Schmidt–Stewart;
  Konyagin; Huxley) and root-set characterisations (Dearden–Metzger 1997; Maulik 2001)
  are different questions, as the asker notes.
- **What this writeup adds.** A complete proof of the conjectured exact onset (MO 515610
  Question 2) for every prime $`p`$ and degree $`d`$, combining two new averaging bounds
  (consecutive-block and translated-product) with an induction on $`d`$ whose only
  finite input is the exact recurrence evaluated for $`29`$ binary triples with
  $`q<64`$ (four of them by direct ratio computation). The source is an unanswered,
  AI-assisted MathOverflow question, not an established open problem.

## Reproducibility

**Original written-proof replay: MIXED.** The finite bridge in the binary exceptional range is **THEOREM-CRITICAL for that written proof only**:
[`checks/verify-monic-sharp-onset.py`](checks/verify-monic-sharp-onset.py) enumerates all
$`29`$ exceptional triples $`(q,e,k)`$ with $`q<64`$, $`q<e<2q`$,
$`\kappa_{e+q}\le k<\kappa_e+e-q`$, checks the three conditions of the uniform argument for
$`25`$ of them, and evaluates the exact rational recurrence (proved above, only $`\le2`$
parts since $`p=2`$) for the remaining four. The added script
[`checks/sanity_bruteforce_and_sweep.py`](checks/sanity_bruteforce_and_sweep.py) is
**SANITY-ONLY** and independent: brute force over all monic polynomials mod $`p^k`$ in
36 small cases against the recurrence, the iff statement for $`p\in\{2,3,5,7\}`$ and
$`d\le24,18,14,12`$ (3640 cases), and a recount of the 29 triples. Commands and expected
output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`audit_a3_ranked_closure`](../../../formalization/KiwiLean/AuditA3Closure.lean)
proves the complete ranked iff for every prime `p`, positive degree `d`, and every
precision `k`. The Lean `maxRoots` is proved to be the genuine maximum over monic
integer polynomials by an attainment theorem and a universal competitor bound.
All recurrence laws and the exceptional binary bridge are local Lean theorems.
In particular, the residual enumeration, recurrence table, and exceptional ratios
are checked with `decide +kernel`; the Python bridge above is historical sanity,
not a premise of this closure.

From `formalization/`, run `./replays/check-audit-a3-cold.sh`. The strict 16-module
cold replay passed with fresh source hashes, warnings as errors,
`--error=hasSorry`, and 32 axiom reports using only `propext`,
`Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/AUDIT-A3-SCOPE.md).
