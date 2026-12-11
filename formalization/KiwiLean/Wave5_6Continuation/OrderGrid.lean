import KiwiLean.Wave5_6Continuation.ShiftKernel
import KiwiLean.Wave5_6Continuation.KernelApprox
import Mathlib.MeasureTheory.Function.Floor

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

def sameOrder {n : ℕ} (x y : Tape n) : Prop :=
  ∀ i j, x i < x j ↔ y i < y j

def cell (N : ℕ) (x : I) : Fin (N+1) :=
  ⟨⌊(N:ℝ)*(x:ℝ)⌋₊, Nat.lt_succ_of_le (by
      have ha : 0 ≤ (N:ℝ)*(x:ℝ) := mul_nonneg (by positivity) x.property.1
      have hb : (N:ℝ)*(x:ℝ) ≤ N := mul_le_of_le_one_right (by positivity) x.property.2
      exact_mod_cast (Nat.floor_le ha).trans hb)⟩

theorem measurable_cell (N : ℕ) : Measurable (cell N) := by
  have h : Measurable (fun x : I => (N:ℝ)*(x:ℝ)) := measurable_const.mul measurable_subtype_coe
  apply measurable_to_countable'
  intro j
  have he : (cell N) ⁻¹' {j} = (fun x : I => ⌊(N:ℝ)*(x:ℝ)⌋₊) ⁻¹' {j.val} := by
    ext x; exact ⟨fun hx => congrArg Fin.val hx, fun hx => Fin.ext hx⟩
  rw [he]
  exact h.nat_floor (measurableSet_singleton _)

theorem cell_close {N : ℕ} (hN : 0 < N) {x y : I} (h : cell N x = cell N y) :
    |(x:ℝ)-(y:ℝ)| ≤ (N:ℝ)⁻¹ := by
  have H : ⌊(N:ℝ)*(x:ℝ)⌋₊ = ⌊(N:ℝ)*(y:ℝ)⌋₊ := congrArg Fin.val h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx := Nat.floor_le (mul_nonneg hN'.le x.property.1)
  have hy := Nat.floor_le (mul_nonneg hN'.le y.property.1)
  have hx' := Nat.lt_floor_add_one ((N:ℝ)*(x:ℝ))
  have hy' := Nat.lt_floor_add_one ((N:ℝ)*(y:ℝ))
  rw [H] at hx hx'
  rw [abs_le]
  have ha : (x:ℝ)-(y:ℝ) ≤ 1/(N:ℝ) := by rw [le_div_iff₀ hN']; nlinarith
  have hb : (y:ℝ)-(x:ℝ) ≤ 1/(N:ℝ) := by rw [le_div_iff₀ hN']; nlinarith
  rw [one_div] at ha hb
  exact ⟨by linarith,ha⟩

abbrev GridType (m N : ℕ) :=
  (Fin m → Fin (N+1)) × (Fin m → Fin m → Bool)

def label {m : ℕ} (N : ℕ) (x : Tape m) : GridType m N :=
  (fun i => cell N (x i),fun i j => decide (x i < x j))

theorem measurable_label (m N : ℕ) : Measurable (label (m:=m) N) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    exact fun i => (measurable_cell N).comp (measurable_pi_apply i)
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have H := measurableSet_lt (measurable_pi_apply (X:=fun _ : Fin m => I) i)
      (measurable_pi_apply j)
    change Measurable (fun x : Tape m => decide (x i < x j))
    have Hm : Measurable (fun x : Tape m => if x i < x j then true else false) :=
      Measurable.ite H measurable_const measurable_const
    convert Hm using 1
    funext x
    by_cases h : x i < x j <;> simp [h]

def gridRep (m N : ℕ) (c : GridType m N) : Tape m := by
  classical
  exact if h : ∃ x, label N x = c then Classical.choose h else fun _ => 0

theorem gridRep_label {m N : ℕ} (x : Tape m) :
    label N (gridRep m N (label N x)) = label N x := by
  unfold gridRep
  split
  · rename_i h
    exact Classical.choose_spec h
  · rename_i h
    exact (h ⟨x,rfl⟩).elim

theorem gridRep_order {m N : ℕ} (x : Tape m) :
    sameOrder x (gridRep m N (label N x)) := by
  intro i j
  have H := congrArg (fun c : GridType m N => c.2 i j) (gridRep_label (N:=N) x)
  change decide (gridRep m N (label N x) i < gridRep m N (label N x) j) =
    decide (x i < x j) at H
  exact (decide_eq_decide.mp H).symm

theorem gridRep_close {m N : ℕ} (hN : 0 < N) (x : Tape m) (i : Fin m) :
    |(x i:ℝ)-(gridRep m N (label N x) i:ℝ)| ≤ (N:ℝ)⁻¹ :=
  cell_close hN (congrArg (fun c : GridType m N => c.1 i) (gridRep_label x).symm)

def badStrip {m : ℕ} (δ : ℝ) (x : Tape m) : Set (Tape m) :=
  ⋃ p : Fin m × Fin m, {y : Tape m | |(x p.1:ℝ)-(y p.2:ℝ)| ≤ δ}

theorem measurable_badStrip {m : ℕ} (δ : ℝ) (x : Tape m) :
    MeasurableSet (badStrip δ x) := by
  apply MeasurableSet.iUnion
  intro p
  apply measurableSet_le
  · fun_prop
  · exact measurable_const

theorem unitInterval_near_measure (a : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume : Measure I).real {b | |(a:ℝ)-(b:ℝ)| ≤ δ} ≤ 2*δ := by
  let s : Set I := {b | |(a:ℝ)-(b:ℝ)| ≤ δ}
  have hh : Subtype.val '' s ⊆ Set.Icc ((a:ℝ)-δ) ((a:ℝ)+δ) := by
    rintro _ ⟨b,hb,rfl⟩
    change |(a:ℝ)-(b:ℝ)| ≤ δ at hb
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact ⟨by linarith,by linarith⟩
  have ht : (volume : Measure ℝ) (Set.Icc ((a:ℝ)-δ) ((a:ℝ)+δ)) ≠ ∞ := by
    simp [Real.volume_Icc]
  change ((volume : Measure I) s).toReal ≤ _
  rw [unitInterval.volume_apply]
  apply (ENNReal.toReal_mono ht (measure_mono hh)).trans
  rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ (a:ℝ)+δ-((a:ℝ)-δ))]
  linarith

theorem badStrip_volume {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x : Tape m) :
    (volume : Measure (Tape m)).real (badStrip δ x) ≤ (m:ℝ)^2*(2*δ) := by
  change (volume : Measure (Tape m)).real (⋃ p : Fin m × Fin m, _) ≤ _
  apply (measureReal_iUnion_fintype_le _).trans
  have hv (p : Fin m × Fin m) :
      (volume : Measure (Tape m)).real {y | |(x p.1:ℝ)-(y p.2:ℝ)| ≤ δ} ≤ 2*δ := by
    let s : Set I := {b | |(x p.1:ℝ)-(b:ℝ)| ≤ δ}
    have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
    have he := (measurePreserving_eval (fun _ : Fin m => (volume : Measure I)) p.2).measure_preimage
      hs.nullMeasurableSet
    change ((Measure.pi (fun _ : Fin m => (volume : Measure I))) ((Function.eval p.2) ⁻¹' s)).toReal ≤ 2*δ
    rw [he]
    exact unitInterval_near_measure _ hδ
  calc _ ≤ ∑ _ : Fin m × Fin m, (2*δ) := Finset.sum_le_sum (fun p _ => hv p)
       _ = _ := by simp [pow_two]

end
end KiwiLean.Wave5_6.Continuation
