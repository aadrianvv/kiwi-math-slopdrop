module

public import KiwiLean.Wave19_1Chains
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace KiwiLean.Wave19_1
open Finset
open scoped Classical
noncomputable section
variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
variable (ev : I → E →ₗ[ℝ] ℝ) (center : Finset I → E)

/-- Peeling a support center gives a nonnegative combination on a nested chain.
The submodule encodes homogeneous linear constraints such as equal factor masses. -/
theorem cone_coverage (V : Submodule ℝ E)
    (separates : ∀ x : E, (∀ i, ev i x = 0) → x = 0)
    (hc : ∀ x ∈ V, (∀ i, 0 ≤ ev i x) → (posSupp ev x).Nonempty →
      let c := center (posSupp ev x)
      c ∈ V ∧ (∀ i, 0 ≤ ev i c) ∧ posSupp ev c = posSupp ev x)
    (x : E) (hx : x ∈ V) (hn : ∀ i, 0 ≤ ev i x) :
    ∃ (s : Finset E) (w : E → ℝ), CenterChain ev center s ∧
      (∀ v ∈ s, posSupp ev v ⊆ posSupp ev x) ∧
      (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v • v = x := by
  classical
  by_cases he : (posSupp ev x).Nonempty
  · let c := center (posSupp ev x)
    obtain ⟨hcV,hcn,hcs⟩ := hc x hx hn he
    change posSupp ev c = _ at hcs
    let r (i : I) := ev i x / ev i c
    obtain ⟨j,hj,hmin⟩ := exists_min_image (posSupp ev x) r he
    have cp (i) (hi : i ∈ posSupp ev x) : 0 < ev i c := (mem_posSupp ..).mp (hcs ▸ hi)
    have ha : 0 < r j := div_pos ((mem_posSupp ..).mp hj) (cp j hj)
    let y := x - r j • c
    have ey (i) : ev i y = ev i x - r j * ev i c := by simp [y]
    have yn (i) : 0 ≤ ev i y := by
      rw [ey,sub_nonneg]
      by_cases hi : i ∈ posSupp ev x
      · exact (le_div_iff₀ (cp i hi)).mp (hmin i hi)
      · have hi' : i ∉ posSupp ev c := hcs ▸ hi
        have hz : ev i c = 0 := le_antisymm (le_of_not_gt (fun h => hi' ((mem_posSupp ..).mpr h))) (hcn i)
        simpa [hz] using hn i
    have sub : posSupp ev y ⊆ posSupp ev x := by
      intro i hi
      have hh := (mem_posSupp ev i y).mp hi
      rw [ey] at hh
      exact (mem_posSupp ..).mpr (lt_of_le_of_lt (mul_nonneg ha.le (hcn i)) (sub_pos.mp hh))
    have hj' : j ∉ posSupp ev y := by
      rw [mem_posSupp,ey]
      simp [r,div_mul_cancel₀ _ (cp j hj).ne']
    have dec : (posSupp ev y).card < (posSupp ev x).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => hj' (h ▸ hj)⟩)
    obtain ⟨s,w,hs,hsupp,hw,hsum⟩ := cone_coverage V separates hc y
      (V.sub_mem hx (V.smul_mem _ hcV)) yn
    have fresh : c ∉ s := fun h => hj' (hsupp c h (hcs ▸ hj))
    refine ⟨insert c s,fun v => if v = c then r j else w v,⟨?_,?_⟩,?_,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨by rw [hcs],hcs ▸ he,hcn⟩
      · exact hs.1 v hv
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact Or.inl (Subset.rfl)
      · exact Or.inr (hcs ▸ (hsupp v hv).trans sub)
      · exact Or.inl (hcs ▸ (hsupp u hu).trans sub)
      · exact hs.2 u hu v hv
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hcs.le
      · exact (hsupp v hv).trans sub
    · intro v hv
      dsimp only
      split_ifs with h
      · exact ha.le
      · exact hw v (mem_of_mem_insert_of_ne hv h)
    · simp only [sum_insert fresh,↓reduceIte]
      have eq := sum_congr (s₁ := s) (s₂ := s) rfl (fun v hv =>
        congrArg (fun a : ℝ => a • v) (ite_eq_right (show v ≠ c from fun h => fresh (h ▸ hv)) :
          (if v = c then r j else w v) = w v))
      rw [eq,hsum]
      simp [y]
  · have hz := separates x fun i => le_antisymm
          (le_of_not_gt (fun h => he ⟨i,(mem_posSupp ..).mpr h⟩)) (hn i)
    exact ⟨∅,0,by simp [CenterChain],by simp,by simp,by simp [hz]⟩
termination_by (posSupp ev x).card

#print axioms cone_coverage
end
end KiwiLean.Wave19_1
