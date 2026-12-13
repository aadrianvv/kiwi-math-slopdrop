import KiwiLean.P5e.ParentTest
import KiwiLean.P5e.ShortExtension

/-! Vertical dyadic compression turns an arbitrary fixed Lipschitz bound
into the unit bound used by the geometric proof. A compressed square pulls
back to a union of at most 2^m ordinary squares at the same time scale. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory Visits Finset Spatial
noncomputable section

def shrink (m : ℕ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((2:ℝ)^m)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem shrink_apply (m : ℕ) (z : Plane) :
    shrink m z = (z.1,z.2/(2:ℝ)^m) := by
  change (z.1,((2:ℝ)^m)⁻¹*z.2) = _
  rw [div_eq_inv_mul]

theorem shrink_norm (m : ℕ) (z : Plane) : ‖shrink m z‖ ≤ ‖z‖ := by
  rw [shrink_apply,Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (by
    rw [norm_div,Real.norm_of_nonneg (show 0 ≤ (2:ℝ)^m by positivity)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

theorem shrink_succ (m : ℕ) (z : Plane) :
    (shrink (m+1) z).2 = (shrink m z).2/2 := by
  rw [shrink_apply,shrink_apply,pow_succ]
  dsimp
  ring

theorem cover_square (m R : ℕ) (p : Plane) :
    ∃ C : Finset Plane, C.card ≤ 2^m ∧ ∀ z, InSquare R p (shrink m z) →
      ∃ q ∈ C, InSquare R q z := by
  classical
  induction m generalizing p with
  | zero =>
    refine ⟨{p},by simp,fun z hz ↦ ⟨p,mem_singleton_self _,?_⟩⟩
    simpa [shrink_apply] using hz
  | succ m ih =>
    let r := 1/(2*(R:ℝ))
    obtain ⟨C,hC,hc⟩ := ih (p.1,2*p.2-r)
    obtain ⟨D,hD,hd⟩ := ih (p.1,2*p.2+r)
    refine ⟨C ∪ D,(card_union_le _ _).trans ((Nat.add_le_add hC hD).trans_eq
      (by rw [pow_succ,Nat.mul_two])),?_⟩
    intro z hz
    have hx : |(shrink m z).1-p.1| ≤ r := by
      simpa only [shrink_apply] using hz.1
    have hy : |(shrink m z).2/2-p.2| ≤ r := by rw [← shrink_succ]; exact hz.2
    rw [abs_le] at hy
    rcases le_total (shrink m z).2 (2*p.2) with h|h
    · have he : |(shrink m z).2-(2*p.2-r)| ≤ r := by rw [abs_le]; constructor <;> linarith
      obtain ⟨q,hq,hq'⟩ := hc z ⟨hx,he⟩
      exact ⟨q,mem_union_left _ hq,hq'⟩
    · have he : |(shrink m z).2-(2*p.2+r)| ≤ r := by rw [abs_le]; constructor <;> linarith
      obtain ⟨q,hq,hq'⟩ := hd z ⟨hx,he⟩
      exact ⟨q,mem_union_right _ hq,hq'⟩

theorem cover_occupied (m R : ℕ) (p : Plane) (X : ℝ → Plane) :
    ∃ C : Finset Plane, C.card ≤ 2^m ∧
      occupied R p (shrink m ∘ X) ⊆ C.biUnion (fun q ↦ occupied R q X) := by
  classical
  obtain ⟨C,hC,hc⟩ := cover_square m R p
  refine ⟨C,hC,?_⟩
  intro i hi
  obtain ⟨h₁,t,ht,hu,hz⟩ := mem_filter.mp hi
  obtain ⟨q,hq,hw⟩ := hc (X t) hz
  exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨h₁,t,ht,hu,hw⟩⟩

#print axioms cover_occupied
end
end KiwiLean.P5e.Squash