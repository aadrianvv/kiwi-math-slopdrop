import KiwiLean.R399.Traces
import KiwiLean.R399.SuffixDensity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R399 §4: online separation on adaptively revealed columns

The two endpoint parts need not be constant on the probes. For each
suffix we put all parts carrying a trace of the first endpoint on the
left. Mixed *internal* parts are allowed to be on both sides. A later
pair cannot go from the exclusive left side to the exclusive right
side. This constructs a cut directly, without choosing a path.
-/

set_option autoImplicit false
open Finset
open scoped Classical

namespace KiwiLean.R399

variable {ι R C B T : Type*} [LinearOrder ι]
  {E : Finset ι} {parts : Finset B} {part : R → B} {u v : ι → R}
  {a k w q : ℕ}

/-- Only trace agreement is used. This version applies equally to any
finite family of labels carried by the rows. -/
theorem suffix_cuts_of_labels (lab : ι → R → T) (bad : ι → Finset B)
    (hi : ∀ x, part x ∈ parts)
    (hbad : ∀ t ∈ E, (bad t).card ≤ k)
    (hconst : ∀ t ∈ E, ∀ x y, part x = part y → part x ∉ bad t → lab t x = lab t y)
    (hdisj : ∀ t ∈ E, ∀ x y, part x = part (u t) → part y = part (v t) →
      lab t x ≠ lab t y)
    (hlate : ∀ t ∈ E, ∀ s ∈ E, t < s → lab t (u s) = lab t (v s)) :
    SuffixCuts E parts (part ∘ u) (part ∘ v) (k+2) := by
  refine ⟨fun t _ => ?_,fun t ht => ?_⟩
  · simp only [ends,Function.comp_apply,insert_subset_iff,singleton_subset_iff]
    exact ⟨hi _,hi _⟩
  let p := part (u t)
  let r := part (v t)
  let L (c : B) : Prop := ∃ x y, part x = p ∧ part y = c ∧ lab t x = lab t y
  have hp : L p := ⟨u t,u t,rfl,rfl,rfl⟩
  have hr : ¬L r := by
    rintro ⟨x,y,hx,hy,he⟩
    exact hdisj t ht x y hx hy he
  let M (c : B) : Prop := c ∈ bad t ∧ c ≠ p ∧ c ≠ r
  let A := parts.filter fun c => L c ∨ M c
  let D := parts.filter fun c => ¬L c ∨ M c
  have ha (x : R) (hx : L (part x)) : part x ∈ A :=
    mem_filter.mpr ⟨hi x,.inl hx⟩
  have hpush (x y : R) (hxy : lab t x = lab t y) (hx : part x ∉ D) :
      part x ∈ A ∧ part y ∈ A := by
    have hl : L (part x) := by
      by_contra hn
      exact hx (mem_filter.mpr ⟨hi x,.inl hn⟩)
    refine ⟨ha x hl,ha y ?_⟩
    by_cases h : part x = p
    · exact ⟨x,y,h,rfl,hxy⟩
    have hgood : part x ∉ bad t := by
      intro hb
      exact hx (mem_filter.mpr ⟨hi x,.inr ⟨hb,h,fun he => hr (he ▸ hl)⟩⟩)
    obtain ⟨x',z,hx',hz,he⟩ := hl
    exact ⟨x',y,hx',rfl,he.trans ((hconst t ht x z hz.symm hgood).symm.trans hxy)⟩
  refine ⟨A,D,?_,?_,?_,?_,?_⟩
  · ext c
    simp only [A,D,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      by_cases hl : L c
      · exact .inl ⟨h,.inl hl⟩
      exact .inr ⟨h,.inl hl⟩
  · have hs : A ∩ D ⊆ bad t := by
      intro c hc
      obtain ⟨ha',hd'⟩ := mem_inter.mp hc
      rcases (mem_filter.mp ha').2 with h | h
      · exact ((mem_filter.mp hd').2.resolve_left (not_not.mpr h)).1
      · exact h.1
    exact Nat.add_le_add_right ((card_le_card hs).trans (hbad t ht)) _
  · refine mem_sdiff.mpr ⟨ha _ hp,?_⟩
    intro h
    exact ((mem_filter.mp h).2.resolve_left (not_not.mpr hp)).2.1 rfl
  · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi _,.inl hr⟩,?_⟩
    intro h
    exact ((mem_filter.mp h).2.resolve_left hr).2.2 rfl
  · intro s hs hts
    have he := hlate t ht s hs hts
    simp only [ends,Function.comp_apply,insert_subset_iff,singleton_subset_iff]
    by_cases hu : part (u s) ∈ D
    · by_cases hv : part (v s) ∈ D
      · exact .inr ⟨hu,hv⟩
      · exact .inl (hpush _ _ he.symm hv).symm
    exact .inl (hpush _ _ he hu)


variable {row : R → C → Prop} {X : Finset C} {Z W : ι → Finset C}

/-- The diameter hypothesis is used twice, once at each end. -/
theorem robust_disagreement (hc : StaticClusters row X part parts a k q)
    {Y : Finset C} (hY : Y ⊆ X) (hn : Y.card = 8*k^2)
    {x y x' y' : R} (hxy : ∀ c ∈ Y, row x c ≠ row y c)
    (hx : part x' = part x) (hy : part y' = part y) :
    4*k^2 ≤ (disagree row Y x' y').card := by
  let A := disagree row X x' x
  let B' := disagree row X y' y
  let D := disagree row Y x' y'
  have hs : Y ⊆ (A ∪ B') ∪ D := by
    intro c h
    by_cases h₁ : row x' c = row x c
    · by_cases h₂ : row y' c = row y c
      · exact mem_union.mpr (.inr ((mem_disagree row).mpr
          ⟨h,by rw [h₁,h₂]; exact hxy c h⟩))
      exact mem_union.mpr (.inl (mem_union.mpr (.inr ((mem_disagree row).mpr ⟨hY h,h₂⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl ((mem_disagree row).mpr ⟨hY h,h₁⟩))))
  have h₁ := (card_le_card hs).trans (card_union_le _ _)
  have h₂ : (A ∪ B').card ≤ 2*k^2 + 2*k^2 :=
    (card_union_le _ _).trans (Nat.add_le_add (hc.diameter _ _ hx) (hc.diameter _ _ hy))
  change 4*k^2 ≤ D.card
  omega

/-- The suffix condition is exactly agreement of *actual* later endpoints
on each earlier probe. The clusters need only exist on the final X. -/
theorem online_cuts (hc : StaticClusters row X part parts a k q)
    (hZ : ∀ t ∈ E, Z t ⊆ X)
    (hn : ∀ t ∈ E, (Z t).card = 8*k^2)
    (hd : ∀ t ∈ E, ∀ c ∈ Z t, row (u t) c ≠ row (v t) c)
    (hw : ∀ t ∈ E, (W t).card ≤ w)
    (hp : ∀ t ∈ E, Probe row (4*k^2) (Z t) (W t))
    (hlate : ∀ t ∈ E, ∀ s ∈ E, t < s → Agree row (W t) (u s) (v s)) :
    SuffixCuts E parts (part ∘ u) (part ∘ v) (2*a*w+2) := by
  let bad (t : ι) := (W t).biUnion (mixedParts row part parts)
  refine suffix_cuts_of_labels (fun t => trace row (W t)) bad hc.inside ?_ ?_ ?_
    (fun t ht s hs he => (agree_iff_trace row).mp (hlate t ht s hs he))
  · intro t ht
    have h := card_biUnion_le_card_mul (W t) (mixedParts row part parts) (2*a)
      (fun c h => hc.crossing c (hZ t ht ((hp t ht).1 h)))
    exact h.trans ((Nat.mul_le_mul_right _ (hw t ht)).trans_eq (Nat.mul_comm _ _))
  · intro t ht x y hxy hgood
    apply (agree_iff_trace row).mp
    intro c h
    by_contra hn'
    exact hgood (mem_biUnion.mpr ⟨c,h,mem_filter.mpr
      ⟨hc.inside x,x,y,rfl,hxy.symm,hn'⟩⟩)
  · intro t ht x y hx hy he
    exact (hp t ht).2 x y (robust_disagreement hc (hZ t ht) (hn t ht) (hd t ht) hx hy)
      ((agree_iff_trace row).mpr he)

/-- **R399 §4, online separation**. The second estimate counts probes
with repetitions across different events. Both inequalities are written
without division, with q multiplied on the left-hand side. -/
theorem online_bound (hc : StaticClusters row X part parts a k q)
    (hZ : ∀ t ∈ E, Z t ⊆ X)
    (hn : ∀ t ∈ E, (Z t).card = 8*k^2)
    (hd : ∀ t ∈ E, ∀ c ∈ Z t, row (u t) c ≠ row (v t) c)
    (hw : ∀ t ∈ E, (W t).card ≤ w)
    (hp : ∀ t ∈ E, Probe row (4*k^2) (Z t) (W t))
    (hlate : ∀ t ∈ E, ∀ s ∈ E, t < s → Agree row (W t) (u s) (v s)) :
    E.card * q ≤ 4*(2*a*w+2)*a*X.card ∧
      (∑ t ∈ E, (W t).card) * q ≤ 4*(2*a*w+2)*a*w*X.card := by
  have he := (online_cuts hc hZ hn hd hw hp hlate).density
  have h₁ : E.card * q ≤ 4*(2*a*w+2)*a*X.card := by
    refine (Nat.mul_le_mul_right q he).trans ?_
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hc.size).trans_eq (by ring)
  refine ⟨h₁,?_⟩
  have hs : ∑ t ∈ E, (W t).card ≤ E.card * w := sum_le_card_nsmul _ _ _ hw
  refine (Nat.mul_le_mul_right q hs).trans ?_
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)

end KiwiLean.R399
