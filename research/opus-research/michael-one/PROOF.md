# Michael's nowhere-zero selection problem: deficiency one, nonseparable Y

*AI-generated research draft. It has not been peer reviewed.*

## The question and the verdict

E. Michael, *Some Problems*, in *Open Problems in Topology* (1990), p. 275
([scan](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf)), problem 395:

> **Question 3.2.** Let X be paracompact, Y an infinite-dimensional Banach space, and φ: X → F_c(Y) l.s.c. with each φ(x) a linear subspace of
> deficiency one (or of finite deficiency) in Y. Must φ have a selection f such that f(x) ≠ 0 for every x ∈ X?

Michael conjectured "no", and noted (3.5) that the question was open even for compact metric X.

**Verdict: PARTIAL.** For one fixed finite deficiency k ≥ 1 (in particular deficiency one) the answer is **YES** in each of these cases:

* X compact Hausdorff, or more generally regular Lindelöf, or locally compact and paracompact, and Y **any** infinite-dimensional Banach space;
* X paracompact and Y separable (already in [`../michael/PROOF.md`](../michael/PROOF.md), Theorem B; reproved here);
* X paracompact with Lindelöf number smaller than the density character of Y, and some extensions (Corollary 2).

**Not settled:** paracompact X that is far from Lindelöf (for example a metrizable space that is nowhere locally separable) with Y nonseparable
and dens Y at most the Lindelöf number of X. So the question exactly as printed, "X paracompact", is not completely answered.
Not claimed: anything about deficiency that varies with x. There the answer is no (Theorem A of `../michael/PROOF.md`), and the proof below uses
constancy of the deficiency.

## Statement

Conventions. Spaces are Hausdorff, scalars real. A *selection* is a continuous one. dens is the density character. L(X) ≤ μ means that every
open cover of X has a subcover with at most μ members (μ an infinite cardinal). H is an l.s.c. field on X of closed linear subspaces H_x of Y; *deficiency k* means
dim Y/H_x = k for all x. Lower semicontinuity says: for each v ∈ Y the function x ↦ d(v,H_x) is upper semicontinuous (u.s.c.).

Let V be a closed linear subspace of Y and E ⊂ X. We say that **H avoids V on E** if

> for every selection s of H on X and every continuous η: X → (0,∞) there is a selection s' of H on X with ‖s'−s‖ ≤ η on X and s'(x) ∉ V for all x ∈ E.

**Theorem 1.** Let Y be an infinite-dimensional Banach space, k ≥ 0, X paracompact, and H an l.s.c. field on X of closed subspaces of deficiency k. Suppose

* (a) Y is separable and dim V < ∞; or
* (b) Y is nonseparable, dens V < dens Y, and L(X) ≤ μ for some infinite μ < dens Y.

Then H avoids V on X. In particular (V = {0}, s = 0) H has a selection without zeros.

In case (b) μ = ℵ_0 is always allowed, so Lindelöf X (in particular compact X) and all Y are covered.

**Corollary 2.** Let X be paracompact, Y infinite-dimensional, k ≥ 0, H as above. Suppose X = ∪_{n} C_n with C_n closed (n = 1, 2, …) such that for each n
there is an infinite cardinal μ_n < dens Y such that every point of C_n has a closed neighbourhood in C_n with Lindelöf number ≤ μ_n. Then H has a selection without zeros.
*(Take one C_1 = X and μ_1 = ℵ_0 for locally compact paracompact X, with Y nonseparable.)*

## Idea

Suppose Y is nonseparable and X compact. List a dense set {y_t : t < κ} of Y, κ = dens Y. By transfinite recursion choose exact selections s_t of H with
s_t(x) ∉ V_t whenever y_t ∉ H_x, where V_t is the closed span of the ranges of the earlier s_j. This is possible because V_t is small (dens V_t < κ)
and because {x : y_t ∉ H_x} is a union of countably many closed sets on which the field is under control. The sets G_t = {x : s_t(x) ∉ V_t} are **open**, because
V_t is one fixed closed subspace, and they cover X, because no H_x contains all y_t. Take a partition of unity λ_t subordinate to (G_t) and
f = Σ λ_t s_t. At a point x let t be the largest index with λ_t(x) > 0. The other terms lie in V_t and λ_t(x)s_t(x) does not. So f(x) ≠ 0.

## Four lemmas

Throughout X is paracompact and H is an l.s.c. field of closed linear subspaces on X.

**Lemma 1 (extension).** Let F ⊂ X be closed, s a selection of H on X, η: X → (0,∞) continuous, and h a selection of H|F with ‖h−s‖ ≤ η/2 on F. Then h extends to
a selection s' of H on X with ‖s'−s‖ ≤ η.

*Proof.* Let Ψ(x) = {h(x)} for x ∈ F and Ψ(x) = {z ∈ H_x : ‖z−s(x)‖ ≤ η(x)} for x ∉ F. The values are nonempty, closed and convex. Ψ is l.s.c.: let
z ∈ Ψ(x) ∩ O, O open. If x ∉ F, replace z by a point of the segment [z,s(x)] near z, so that ‖z−s(x)‖ < η(x); if x ∈ F this strict inequality holds already. By
lower semicontinuity of H and continuity of s and η, for all x' near x there is a point of H_{x'} in O at distance < η(x') from s(x'). For x' ∉ F it lies in
Ψ(x') ∩ O. If x ∉ F, points near x are not in F. If x ∈ F and x' ∈ F is near x, then h(x') ∈ O. Now apply Michael's convex-valued selection theorem. ∎

So *H avoids V on a closed set F as soon as H|F avoids V on F* (apply the latter with s|F and η/2, then Lemma 1).

**Lemma 2 (deficiency 0).** Let H_x = Y for all x and dim Y/V = ∞. Then H avoids V on X.

*Proof.* Y/V is an infinite-dimensional Banach space, so it has a discontinuous linear functional. The kernel of that functional is a dense linear subspace different
from Y/V. Its preimage D in Y is a linear subspace containing V, dense in Y (the quotient map is open), and D ≠ Y. As D is a linear subspace we may choose w ∈ Y∖D with
‖w‖ ≤ 1/2. Given s and η, the open sets {x : ‖s(x)/η(x) − d‖ < 1/2}, d ∈ D, cover X. A locally finite partition of unity subordinate to them gives a continuous a: X → Y with values in D and
‖a − s/η‖ < 1/2. Let s' = η·(a+w). Then ‖s'−s‖ ≤ η, and s'(x) ∉ D because a(x) ∈ D and w ∉ D. So s'(x) ∉ V. ∎

**Lemma 3 (countable unions).** If H avoids V on each of the closed sets E_1, E_2, …, then H avoids V on ∪E_n.

*Proof.* Let s_0 = s. Given s_0, …, s_{n−1}, let s_n be a selection with s_n ∉ V on E_n and ‖s_n − s_{n−1}‖ ≤ η_n := 2^{−n−1}min(η, δ_1, …, δ_{n−1}), and choose a
continuous δ_n: X → (0,1] with δ_n(x) ≤ dist(s_n(x),V) for x ∈ E_n. Such δ_n exists: the function max(1, 1/dist(s_n(x),V)) is continuous on the closed set E_n; extend it
to X by Tietze, replace the extension by its maximum with 1, and take the reciprocal. For n ≥ 2 we have η_n ≤ 2^{−n−1}, so s_n converges uniformly to a continuous s', and s'(x) ∈ H_x as H_x is
closed. Also ‖s'−s‖ ≤ Σ η_n ≤ η/2. If x ∈ E_i, then ‖s'(x) − s_i(x)‖ ≤ Σ_{n>i} 2^{−n−1}δ_i(x) ≤ dist(s_i(x),V)/2, so s'(x) ∉ V. ∎

**Lemma 4 (one vector).** Let H have deficiency k ≥ 1, let v ∈ Y, ‖v‖ = 1, m ≥ 1, and F = F(v,m) = {x : d(v,H_x) ≥ 1/m}. Then F is closed, and
K_x = H_x + Rv (x ∈ F) is an l.s.c. field on F of closed subspaces of deficiency k−1. If K avoids V + Rv on F, then H avoids V on F.

*Proof.* F is closed because d(v,H_x) is u.s.c. in x. For x ∈ F, v ∉ H_x, so K_x is closed of deficiency k−1. K is l.s.c. since d(b,K_x) = inf_c d(b−cv,H_x) is an
infimum of u.s.c. functions.

For x ∈ F and b ∈ K_x there is a unique c = c_x(b) ∈ R with b − cv ∈ H_x, and |c|/m ≤ |c|d(v,H_x) = d(cv,H_x) = d(b,H_x). So

  (1) |c_x(b)| ≤ m·d(b,H_x).

*If g is a selection of K on F, then γ(x) = c_x(g(x)) is continuous on F.* Fix x. For x' ∈ F we have g(x') − γ(x')v ∈ H_{x'}, so

  |γ(x')−γ(x)|/m ≤ d((γ(x')−γ(x))v, H_{x'}) = d(g(x')−γ(x)v, H_{x'}) ≤ ‖g(x')−g(x)‖ + d(g(x)−γ(x)v, H_{x'}).

As x' → x the first term tends to 0. So does the second, by lower semicontinuity of H, because g(x)−γ(x)v ∈ H_x.

Now let s be a selection of H on X and η given. s|F is a selection of K. By assumption there is a selection g of K on F with ‖g−s‖ ≤ η/(2(1+m)) and g(x) ∉ V+Rv. Let
h(x) = g(x) − γ(x)v. Then h is continuous, h(x) ∈ H_x, and h(x) ∉ V. By (1), |γ(x)| ≤ m d(g(x),H_x) ≤ m‖g(x)−s(x)‖. So ‖h−s‖ ≤ (1+m)‖g−s‖ ≤ η/2 on F. Extend h by Lemma 1. ∎

## Proof of Theorem 1

Induction on k, for all X, H, V satisfying the hypotheses simultaneously (Y fixed). In case (b) fix μ as well.

**k = 0.** In both cases dim Y/V = ∞: clear in (a); in (b), if dim Y/V < ∞, then dens Y ≤ max(ℵ_0, dens V) < dens Y. Use Lemma 2.

**k ≥ 1.** *Step 1. For every v ∈ Y∖{0} and every V as in the theorem, H avoids V on C_v = {x : v ∉ H_x}.* We may take ‖v‖ = 1. Then C_v = ∪_m F(v,m). The set F = F(v,m) is
closed in X, so it is paracompact, and in case (b) L(F) ≤ μ. The space V + Rv is closed and again satisfies the condition on V. By the induction hypothesis K avoids V+Rv on F.
By Lemma 4, H avoids V on F(v,m). Now use Lemma 3.

*Step 2, case (a).* Let {y_n} be a countable dense subset of Y, with 0 omitted. As H_x is closed and H_x ≠ Y, each x lies in some C_{y_n}. So X = ∪C_{y_n} = ∪_{n,m} F(y_n/‖y_n‖, m), and
Lemma 3, applied to these countably many closed sets, gives the claim (H avoids V on each of them by Step 1).

*Step 2, case (b).* Let κ = dens Y > μ ≥ ℵ_0, and let {y_t : t < κ} be a dense subset of Y∖{0}. Let s and η be given. By recursion on t < κ choose a selection s_t of H on X such that

  ‖s_t‖ ≤ η on X, and s_t(x) ∉ V_t for all x with y_t ∉ H_x,

where V_t is the closed linear span of V ∪ s(X) ∪ ∪_{j<t} s_j(X). This is possible: the continuous image of X under s or s_j is a metric space with Lindelöf number ≤ μ, so it
has density ≤ μ. Hence dens V_t ≤ max(dens V, μ, |t|) < κ, and Step 1 applies with v = y_t, with V_t in the place of V, and with the zero selection in the place of s.

Let G_t = {x : s_t(x) ∉ V_t} = {x : dist(s_t(x),V_t) > 0}. G_t is open and contains C_{y_t}. The G_t (t < κ) cover X, because no H_x contains the dense set {y_t}. Let
(λ_t)_{t<κ} be a locally finite partition of unity with {λ_t > 0} ⊂ G_t, and

  f = s + Σ_{t<κ} λ_t s_t.

f is a continuous selection of H (locally a finite sum, and H_x is linear) and ‖f−s‖ ≤ η. Let x ∈ X. The set {t : λ_t(x) > 0} is finite and nonempty. Let t be its largest element.
Then s(x) + Σ_{j<t} λ_j(x)s_j(x) ∈ V_t, while λ_t(x)s_t(x) ∉ V_t because x ∈ G_t. So f(x) ∉ V_t, and hence f(x) ∉ V. ∎

## Proof of Corollary 2

If Y is separable no such μ_n exists; use Theorem 1(a). Let Y be nonseparable. By Lemma 1 and Lemma 3 with V = {0} it suffices that H|C_n avoids {0} on C_n for each n.
Write C = C_n, μ = μ_n.

*C is a disjoint union of clopen subsets W with L(W) ≤ μ.* Let 𝒰 be a locally finite open cover of C by nonempty sets whose closures have Lindelöf number ≤ μ (C is paracompact). The closure of a
member U can be covered by open sets each meeting only finitely many members of 𝒰, hence by at most μ of them; so U meets at most μ members. Hence each class of
the equivalence relation on 𝒰 generated by "U ∩ U' ≠ ∅" has at most μ members. The unions W of the classes are open, pairwise disjoint and cover C, so they are
clopen, and each is a union of at most μ closed sets with Lindelöf number ≤ μ.

Theorem 1(b) applies on each W separately, and the pieces together form a continuous selection on C. ∎

## Remarks

1. *Where constancy of the deficiency is used.* (i) K must again be a field of constant deficiency, so that the induction ends with the constant field Y, where Lemma 2 applies.
   (ii) The sets C_{y_t} must cover X, that is, H_x ≠ Y for all x. In Theorem A of `../michael/PROOF.md` (deficiency 0 or 1) (ii) fails at the points with φ(x) = Y.
2. *Where the Lindelöf number is used.* Only to bound dens s_t(X). It is enough that dens V_t < dens Y, that is, that one fixed small closed subspace contains the values of all earlier selections on all of X.
3. *Compact X.* Then only finitely many s_t occur in f, but the choice of these finitely many indices comes from the cover (G_t), which needs all t < κ.
4. *Consequence for Michael's list.* The compact metric case of Question 3.2, mentioned as open in his Remark 3.5, has the answer "yes" for deficiency one and every infinite-dimensional Banach
   space Y. This is opposite to his conjecture. With the varying-deficiency counterexample over the Hilbert cube, only the case described under "Not settled" remains.

## Where to look for errors

1. Lemma 4: continuity of γ, and the fact that passing from K to H loses only the factor 1+m, while avoidance of V+Rv by g becomes avoidance of V by h.
2. Step 2(b): the recursion uses that V_t is a single closed subspace for all x. This makes G_t open and makes the "largest index" argument work. Check dens V_t < κ, also for singular κ
   (it holds, since each of the three cardinals dens V, μ, |t| is < κ and only finitely many are compared).
3. The quantifiers in the induction: the statement for k−1 is used on the closed subspace F of X, for the field K, and for *every* admissible V, in particular V_t + Rv.

What was checked: each step was rederived by the author. The theorem was compared with the known counterexample (Remark 1) and with the finite-dimensional obstruction (tangent
fields on spheres: there Lemma 2 fails, since dim Y/V = ∞ is needed). There is no numerical test, because nothing here reduces to a finite computation. External facts used:
Michael's convex-valued selection theorem, Tietze's theorem, partitions of unity, and Hamel bases (for discontinuous functionals).

## Literature

See `STATUS.md`. No earlier solution was found. Gutev's survey ([arXiv:1805.07638](https://arxiv.org/abs/1805.07638), Question 32) still lists the question as open. Its
Theorem 6.17 gives a zero-avoiding selection only for *norm-continuous* fields, not l.s.c. ones. An empty search does not prove novelty; Michael's 1988 paper *Continuous selections avoiding a set* was not
accessible in the original, and a specialist should be asked.

---

## Remarks added after the review

An independent AI referee rederived every step by hand and tried to break each one
([report](../michael-one-review/REPORT.md)). Verdict: **cases (a), (b), (c) and the stronger avoidance form are
correct; no gap found.** This is not human peer review. The following is part of this document.

1. **Scope: Problem 395 is not closed.** The theorem settles the deficiency-one clause (and any fixed finite
   deficiency) for compact metric X, the case Michael's Remark 3.5 calls open; the answer is yes, against his
   conjecture. The clause as printed, for all paracompact X, stays open when Y is nonseparable with dens Y ≤ L(X) and
   Corollary 2 does not apply.
2. **The flagged steps hold.** The set {x : v ∉ H_x} need not be open; the proof uses only that it is a countable
   union of closed sets F(v,m). In Lemma 4 the coefficient of v is continuous because x and x′ lie in the same F(v,m),
   and the factor 1+m is right. In the recursion, dens V_t ≤ max(dens V, μ, |t|) < κ with μ bounding L(X), so singular
   κ causes no problem, and G_t is open because V_t does not depend on x. Only Michael's 1956 convex selection theorem
   is used, nothing from his 1988 paper.
3. **Known obstructions.** For the varying-deficiency example (Theorem A of `../michael/PROOF.md`) the cover fails at
   points with φ(x) = Y. For tangent fields on spheres Lemma 2 fails: a finite-dimensional space has no proper dense
   subspace. **"Finite" cannot be dropped** (referee's example): ℓ₂-sums of tautological lines over ∏ℝP^{n_i} have
   constant infinite deficiency and no nowhere-zero selection.
4. **Dranishnikov (1990).** The original (Topology Appl. 35, 71–73) was still not reached (the publisher's page refused
   automated access). V. Gutev's survey describes its example as the product of the double coverings
   S^{2^i} → ℝP^{2^i}, which has no two disjoint usco sections; the descriptions found mention no subspaces of finite
   codimension, and the natural linear field attached to it has infinite deficiency. So there is no contradiction. The
   sentence in Repovš–Semenov (p. 208) is most likely a misstatement of "infinite-dimensional": for fixed finite
   codimension over a compact base it would be false by this theorem; for varying codimension it would be prior art
   for the earlier Theorem A. Someone with library access should read the three pages.
5. **Additions suggested by the referee (not written out here).** Theorem 1(a) holds for every closed V with
   dim Y/V = ∞. If some separable subspace of Y lies in no H_x, the answer is yes for every paracompact X, which narrows
   where a counterexample to the open case could be. Corollary 2 also holds in the avoidance form.
6. **Priority.** Nothing earlier was found (web, OpenAlex, Crossref, zbMATH; a web search restricted to
   hexagonmath.org and zenodo.org; works citing Michael 1988 and Dranishnikov 1990 by title only). Not opened:
   Dobrowolski–van Mill, Toruńczyk–West, Uspenskij, Karassev, Valov, Tymchatyn–Zarichnyi. A specialist should be asked
   before any announcement.
