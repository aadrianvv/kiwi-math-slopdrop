import KiwiLean.S0009.CoinStop

/-! Covering an integer interval by at most t shorter intervals
of prescribed width, keeping every child inside its parent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def segment (a : ℤ) (N : ℕ) := Icc a (a+N)

def child (a : ℤ) (N d i : ℕ) := a + (min (N-d) (i*(d+1)) : ℕ)

lemma child_start (a : ℤ) (N d i : ℕ) : child a N d i ∈ segment a N := by
  simp only [child,segment,mem_Icc]
  omega

lemma child_inside (a : ℤ) {N d : ℕ} (p : d ≤ N) (i : ℕ) :
    segment (child a N d i) d ⊆ segment a N := by
  intro z
  simp only [child,segment,mem_Icc]
  omega

lemma child_cover {N d t : ℕ} (l : N < t*(d+1)) {a z : ℤ} (h : z ∈ segment a N) :
    ∃ i < t, z ∈ segment (child a N d i) d := by
  change a ≤ z ∧ z ≤ a+N at h
  let k := (z-a).toNat
  have K : k ≤ N := by unfold k;omega
  refine ⟨k/(d+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr (K.trans_lt l),?_⟩
  have B := Nat.div_mul_le_self k (d+1)
  have D : k < k/(d+1)*(d+1)+(d+1) := Nat.lt_div_mul_add (by omega)
  simp only [child,segment,mem_Icc]
  unfold k at *
  omega

lemma child_measure {μ : Measure Word} [IsFiniteMeasure μ] {A : Set Word}
    (t : ℕ) (E : ℕ → Set Word) {r : ℝ} (p : ∀ i < t, μ.real (E i) ≤ r)
    (q : ∀ w ∈ A, ∃ i < t, w ∈ E i) :
    μ.real A ≤ t*r := by
  have B : A ⊆ ⋃ i ∈ Finset.range t, E i := by
    intro w h
    obtain ⟨i,u,v⟩ := q w h
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr u,v⟩
  apply (measureReal_mono B (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range t) (fun i hi => p i (Finset.mem_range.mp hi))

end KiwiLean.S0009
