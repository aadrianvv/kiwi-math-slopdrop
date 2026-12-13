import KiwiLean.P6b.ExactFanMass
import KiwiLean.P6b.ExactFanShape
import KiwiLean.P6b.ExactCompatible
import KiwiLean.P6b.ExactNonstarRemainder

/-! Exact decomposition by physical supports for star words, leaving
exactly the existing nonstar remainder. Index q represents q+1 edges. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V : Type} {k n q : ℕ} {m : Fin k → ℕ}

def fanSupports (D : Support m) (q : ℕ) : Finset (Support m) :=
  (D.powersetCard q).filter IsFan

theorem mem_fanSupports {D S : Support m} :
    S ∈ fanSupports D q ↔ S ⊆ D ∧ S.card = q ∧ IsFan S := by
  simp only [fanSupports,mem_filter,mem_powersetCard,and_assoc]

def fanTerm (n : ℕ) (D : Support m) (q : ℕ) : ℝ :=
  ∑ S ∈ fanSupports D (q+1), supportMass n S

private def allowed (D : Support m) : Finset (Support m) :=
  insert ∅ ((range D.card).biUnion fun q ↦ fanSupports D (q+1))

private theorem mem_allowed {D S : Support m} :
    S ∈ allowed D ↔ S ⊆ D ∧ (S = ∅ ∨ IsFan S) := by
  rw [allowed,mem_insert,mem_biUnion]
  constructor
  · rintro (rfl|⟨q,_,h⟩)
    · exact ⟨empty_subset _,Or.inl rfl⟩
    · obtain ⟨hs,_,hp⟩ := mem_fanSupports.mp h
      exact ⟨hs,Or.inr hp⟩
  · rintro ⟨hs,h⟩
    by_cases hz : S = ∅
    · exact Or.inl hz
    have hc := card_le_card hs
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    exact Or.inr ⟨S.card-1,mem_range.mpr (by omega),
      mem_fanSupports.mpr ⟨hs,by omega,h.resolve_left hz⟩⟩

private theorem allowed_sum (hn : Fintype.card (Blocks m) = n) (D : Support m) :
    (∑ S ∈ allowed D, supportMass n S) =
      1 + ∑ q ∈ range D.card, fanTerm n D q := by
  have he : ∅ ∉ (range D.card).biUnion (fun q ↦ fanSupports D (q+1)) := by
    intro h
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp h
    have := (mem_fanSupports.mp hq).2.1
    simp at this
  rw [allowed,sum_insert he,empty_supportMass hn,sum_biUnion]
  · rfl
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro S hi hj
    exact hij (Nat.succ.inj ((mem_fanSupports.mp hi).2.1.symm.trans (mem_fanSupports.mp hj).2.1))

theorem support_injective (σ : Within m) :
    Function.Injective (fun w : Interleaving m n ↦ wordSupport w σ) := by
  intro u w he
  dsimp only at he
  apply wordSlots_injective
  ext ⟨x,y⟩
  rw [mem_wordSlots,mem_wordSlots,← mem_wordSupport_at (σ := σ),he,mem_wordSupport_at]

variable [Fintype V] [PartialOrder V] {e : Blocks m ≃ V}

theorem assignment_iff_support (hs : ∀ x y, e x < e y → x.1 < y.1)
    {w : Interleaving m (Fintype.card V)} {σ : Within m} :
    σ ∈ assignments e w ↔ wordSupport w σ ⊆ omissions e := by
  rw [mem_assignments,compatible_iff hs]
  constructor
  · intro h
    rintro ⟨u,v⟩ huv
    obtain ⟨x,rfl⟩ := (assign σ).surjective u
    obtain ⟨y,rfl⟩ := (assign σ).surjective v
    obtain ⟨hlt,hrev⟩ := mem_wordSupport_at.mp huv
    exact h _ _ hlt hrev
  · exact fun h x y hxy hrev ↦ h (mem_wordSupport_at.mpr ⟨hxy,hrev⟩)

private theorem incident_count (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val) :
    (∑ w ∈ univ.filter WordIncident, (assignments e w).card) =
      ∑ S ∈ allowed (omissions e), (supportAssignments (Fintype.card V) S).card := by
  rw [← card_sigma,← card_sigma]
  refine card_bij (fun z _ ↦ ⟨wordSupport z.1 z.2,z.2⟩) ?_ ?_ ?_
  · rintro ⟨w,σ⟩ h
    obtain ⟨hw,hσ⟩ := mem_sigma.mp h
    refine mem_sigma.mpr ⟨mem_allowed.mpr ⟨(assignment_iff_support hs).mp hσ,?_⟩,
      mem_supportAssignments.mpr ⟨w,rfl⟩⟩
    by_cases hz : wordSupport w σ = ∅
    · exact Or.inl hz
    exact Or.inr (fan_of_incident (wide_adjacent hs ho ⟨σ,hσ⟩)
      (mem_filter.mp hw).2 (nonempty_iff_ne_empty.mpr hz))
  · rintro ⟨u,σ⟩ _ ⟨v,τ⟩ _ he
    have hστ : σ = τ := congrArg (fun z : Σ _ : Support m, Within m ↦ z.2) he
    subst τ
    exact congrArg (fun w : Interleaving m (Fintype.card V) ↦
      (⟨w,σ⟩ : Σ _ : Interleaving m (Fintype.card V), Within m))
      (support_injective σ (congrArg Sigma.fst he))
  · rintro ⟨S,σ⟩ h
    obtain ⟨hs',hσ⟩ := mem_sigma.mp h
    obtain ⟨w,hw⟩ := mem_supportAssignments.mp hσ
    change wordSupport w σ = S at hw
    subst S
    obtain ⟨hsub,hcase⟩ := mem_allowed.mp hs'
    refine ⟨⟨w,σ⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      (assignment_iff_support hs).mpr hsub⟩,rfl⟩
    rcases hcase with hz|hh
    · by_contra hn
      obtain ⟨a,b,c,d,hab,_,_⟩ := nonstar_edges w hn
      have hh : (assign σ a,assign σ b) ∈ wordSupport w σ := mem_wordSupport_at.mpr hab
      dsimp only at hz
      rw [hz] at hh
      exact notMem_empty _ hh
    · exact incident_of_fan hh

theorem extensions_fan_split [DecidableEq V] (e : Blocks m ≃ V)
    (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val) :
    (extensions V:ℝ)/(∏ i, (m i).factorial : ℕ) =
      1 + (∑ q ∈ range (omissions e).card, fanTerm (Fintype.card V) (omissions e) q) +
        ∑ w ∈ usableNonstar e, wordMass e w := by
  have he : (∑ w ∈ univ.filter (fun w ↦ ¬WordIncident w), (assignments e w).card) =
      ∑ w ∈ usableNonstar e, (assignments e w).card := by
    symm
    refine sum_subset (fun w hw ↦ mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hw).2.1⟩) (fun w hw hn ↦ ?_)
    by_contra hne
    exact hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2,card_pos.mp (Nat.pos_of_ne_zero hne)⟩)
  rw [extensions_assignments e,← sum_filter_add_sum_filter_not _ WordIncident,
    incident_count hs ho,he,Nat.cast_add,add_div,← allowed_sum (Fintype.card_congr e)]
  simp only [wordMass,supportMass,Nat.cast_sum,sum_div]

#print axioms assignment_iff_support
#print axioms extensions_fan_split
end
end KiwiLean.P6b.Exact
