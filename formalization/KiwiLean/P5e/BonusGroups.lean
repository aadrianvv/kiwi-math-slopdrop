import KiwiLean.P5e.BonusClips

/-! Product cost for any prescribed number of inserted independent
blocks, including the thirty-two used for a fourfold reward. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Set
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} {k n : ℕ} {S : Set (Fin k → E)}

def allBlocks (X : ℕ → Ω → E) (k n : ℕ) (S : Set (Fin k → E)) :=
  {ω | ∀ i < n, gather X (i*k) k ω ∈ S}

def portion (i : Fin n) (w : Fin (n*k) → E) (j : Fin k) : E :=
  w ⟨i.val*k+j.val,by
    have hh := Nat.mul_le_mul_right k i.isLt
    rw [Nat.succ_mul] at hh
    omega⟩

private theorem portion_meas (i : Fin n) :
    Measurable (portion (k := k) (E := E) i) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem allBlocks_eq (X : ℕ → Ω → E) (k n : ℕ) (S : Set (Fin k → E)) :
    allBlocks X k n S =
      gather X 0 (n*k) ⁻¹' (⋂ i : Fin n, portion i ⁻¹' S) := by
  ext ω
  rw [mem_preimage,mem_iInter]
  have he (i : Fin n) : portion i (gather X 0 (n*k) ω) = gather X (i.val*k) k ω := by
    funext j
    simp [portion,gather]
  simp only [mem_preimage,he]
  exact ⟨fun h i ↦ h i.val i.isLt,fun h i hi ↦ h ⟨i,hi⟩⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem allBlocks_succ (X : ℕ → Ω → E) (k n : ℕ) (S : Set (Fin k → E)) :
    allBlocks X k (n+1) S = allBlocks X k n S ∩ gather X (n*k) k ⁻¹' S := by
  ext ω
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (by omega),h n (by omega)⟩
  rintro ⟨h,h'⟩ i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · exact h i hi
  exact h'

namespace Pieces

theorem blocks_meas (P : Pieces μ X) (n : ℕ) (hS : MeasurableSet S) :
    MeasurableSet (allBlocks X k n S) := by
  rw [allBlocks_eq]
  exact (MeasurableSet.iInter fun i ↦ hS.preimage (portion_meas i)).preimage
    (P.gather_meas 0 (n*k))

theorem blocks_exact (P : Pieces μ X) (n : ℕ) (hS : MeasurableSet S) :
    μ.real (allBlocks X k n S) = (μ.real (gather X 0 k ⁻¹' S))^n := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  induction n with
  | zero =>
    have he : allBlocks X k 0 S = univ := by ext; simp [allBlocks]
    rw [he,probReal_univ,pow_zero]
  | succ n ih =>
    let T := ⋂ i : Fin n, portion i ⁻¹' S
    have ht : MeasurableSet T := MeasurableSet.iInter fun i ↦ hS.preimage (portion_meas i)
    have he := (P.disjoint_blocks (s := 0) (t := n*k) (k := n*k) (by omega) k)
      |>.measure_inter_preimage_eq_mul T S ht hS
    change μ (gather X 0 (n*k) ⁻¹' (⋂ i : Fin n, portion i ⁻¹' S) ∩ _) =
      μ (gather X 0 (n*k) ⁻¹' (⋂ i : Fin n, portion i ⁻¹' S)) * _ at he
    rw [← allBlocks_eq,← allBlocks_succ,(P.gather_same (n*k) 0 k).measure_mem_eq hS] at he
    rw [pow_succ,← ih]
    exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

theorem insert_thirty_two (P : Pieces μ X) {F : (Fin k → E) → ℝ}
    (hF : Measurable F) (h₀ : ∀ w, 0 ≤ F w) {H : ℝ} (hH : 0 < H)
    (hp : 1/4 ≤ normalized μ X F H) {C : Set (Fin k → E)} (hC : MeasurableSet C)
    (hcap : μ.real (gather X 0 k ⁻¹' C)ᶜ ≤ 1/16) :
    (1/16:ℝ)^32 ≤ μ.real {ω | ∀ i < 32,
      H/8 ≤ reward X F (i*k) ω ∧ gather X (i*k) k ω ∈ C} := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  let S := {w | H/8 ≤ F w} ∩ C
  have hs : MeasurableSet S := (measurableSet_le measurable_const hF).inter hC
  have hh : 1/16 ≤ μ.real (gather X 0 k ⁻¹' S) :=
    quarter_cap (G := reward X F 0) hH (hF.comp (P.gather_meas 0 k))
      (ae_of_all _ fun _ ↦ h₀ _) hp hcap
  exact (pow_le_pow_left₀ (by norm_num) hh 32).trans_eq (P.blocks_exact 32 hs).symm

#print axioms blocks_exact
#print axioms insert_thirty_two
end Pieces
end
end KiwiLean.P5e.Bonus