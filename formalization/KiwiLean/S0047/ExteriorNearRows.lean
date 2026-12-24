import KiwiLean.S0047.ExteriorGelfand
import KiwiLean.S0047.ExteriorUniversality
import OAI.RepresentationTheory.Saxl.DominatedSupport

/-! The three near-row labels are always absent from the exterior square of a single
complex Specht, independently of any self-conjugacy or universality hypothesis. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private lemma conjugate_of_reversal {α : Type*} {g h : Equiv.Perm α} (hh : Function.Involutive h)
    (hi : ∀ x, h (g x) = g⁻¹ (h x)) : h⁻¹ * g * h = g⁻¹ := by
  have E : h⁻¹ = h := by
    ext x; apply h.injective; exact (h.apply_symm_apply x).trans (hh x).symm
  ext x
  change h⁻¹ (g (h x)) = g⁻¹ x
  rw [E,hi,hh]

private lemma pair_set_reversal {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    ∃ h : Equiv.Perm α, (∀ i, h i ∈ ({a,b} : Finset α) ↔ i ∈ ({a,b} : Finset α)) ∧ h⁻¹*g*h = g⁻¹ := by
  obtain ⟨h,hh,hi,hab⟩ := exists_pair_reversal g a b
  refine ⟨h,?_,conjugate_of_reversal hh hi⟩
  intro i
  have he (z) : h i = z ↔ i = h z := by
    constructor
    · intro hz; exact (hh i).symm.trans (congrArg h hz)
    · intro hz; exact (congrArg h hz).trans (hh z)
  simp only [Finset.mem_insert,Finset.mem_singleton,he]
  rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
  · rw [ha,hb,or_comm]

private lemma small_set_reversal {α : Type*} [DecidableEq α] [Nonempty α] (g : Equiv.Perm α)
    (S : Finset α) (hS : S.card ≤ 2) :
    ∃ h : Equiv.Perm α, (∀ i, h i ∈ S ↔ i ∈ S) ∧ h⁻¹ * g * h = g⁻¹ := by
  classical
  by_cases h0 : S.card = 0
  · have H := Finset.card_eq_zero.mp h0
    obtain ⟨h,_,hi⟩ := pair_set_reversal g (Classical.arbitrary α) (Classical.arbitrary α)
    exact ⟨h,by simp [H],hi⟩
  by_cases h1 : S.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    simpa using pair_set_reversal g a a
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
  exact pair_set_reversal g a b

/-- The irreducibles `(n)`, `(n-1,1)`, `(n-2,2)` are never alternating-square
constituents of any complex Specht. The geometric hypothesis is independent of enumeration. -/
theorem exterior_near_rows_eq_zero {n : ℕ} (hn : 0 < n) {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (hr : μ.colLen 0 = 1 ∨ μ.colLen 0 = 2 ∧ μ.rowLen 1 ≤ 2) :
    signedMultiplicity a t false = 0 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply exterior_zero_of_row_reversals a t
  intro g
  rcases hr with h | ⟨h,hc⟩
  · obtain ⟨r,_,he⟩ := small_set_reversal g ∅ (by simp)
    refine ⟨r,?_,he⟩
    funext x; apply Fin.ext
    have H := (rowWord t (r x)).isLt; have J := (rowWord t x).isLt
    change (rowWord t (r x)).val = (rowWord t x).val
    omega
  · let j : Fin (μ.colLen 0) := ⟨1,by omega⟩
    let S := Finset.univ.filter fun i => rowWord t i = j
    have hS : S.card ≤ 2 := (rowWord_content t j).le.trans hc
    obtain ⟨r,hs,he⟩ := small_set_reversal g S hS
    refine ⟨r,?_,he⟩
    funext x; apply Fin.ext
    have H := (rowWord t (r x)).isLt; have J := (rowWord t x).isLt
    have H' : (rowWord t (r x)).val = 1 ↔ (rowWord t x).val = 1 := by
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff] using hs x
    change (rowWord t (r x)).val = (rowWord t x).val
    omega

/-- Any self-conjugate witness covering the nonexceptional exterior labels consequently
has each of its three near-row constituents only on the symmetric side. -/
theorem symmetric_only_of_optimal_exterior {n : ℕ} (hn : 10 ≤ n) {α : YoungDiagram} (a : Tableau n α)
    (ha : α.transpose = α) (h : ∀ (ν : YoungDiagram) (u : Tableau n ν),
      ExteriorRequired ν → 0 < signedMultiplicity a u false)
    {μ : YoungDiagram} (t : Tableau n μ) (hr : μ.colLen 0 = 1 ∨ μ.colLen 0=2 ∧ μ.rowLen 1≤2) :
    0 < signedMultiplicity a t true ∧ signedMultiplicity a t false = 0 := by
  have h0 := exterior_near_rows_eq_zero (by omega : 0<n) a t hr
  have hp := universal_of_optimal_exterior hn a ha h t
  have he := signedMultiplicity_sum a t
  exact ⟨by omega,h0⟩

#print axioms exterior_near_rows_eq_zero
#print axioms symmetric_only_of_optimal_exterior
end
end KiwiLean.S0047
