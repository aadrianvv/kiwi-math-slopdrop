import KiwiLean.S0005.CutHarmonic
import KiwiLean.S0005.CutUnion

/-! # Events with harmonic lower bounds and an upper bound on pairs -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Set Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : ℕ → Set Ω} {c C : ℝ}

theorem tail_positive (mE : ∀ i, MeasurableSet (E i)) (cp : 0 < c) (Cp : 0 < C)
    (lo : ∀ i, c * coeffAt i ≤ μ.real (E i))
    (pair : ∀ i j : ℕ, i ≤ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * coeffAt (j-i))
    (m : ℕ) :
    1^2 / (4*C/c) ≤ μ.real (⋃ i : ℕ, E (m+i)) := by
  obtain ⟨n,np,h⟩ := first_large cp lo m
  let D := ∑ i : Fin n, μ.real (E (m+i))
  have dp : 0 < D := lt_of_lt_of_le (by positivity) h
  have b : 2*C*D*partialH n ≤ 4*C/c * D^2 := by
    calc
      _ = 4*C/c * D * (c/2 * partialH n) := by field_simp; ring
      _ ≤ 4*C/c * D * D := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  apply le_trans (union_lower (E:=fun i : Fin n => E (m+i)) (fun _ => mE _)
    zero_lt_one (by positivity : 0 < 4*C/c) dp (one_mul D).le
    ((pair_sum Cp pair m n).trans b))
  exact measureReal_mono (iUnion_subset fun i => subset_iUnion (fun j => E (m+j)) i.val)

theorem frequent_positive (mE : ∀ i, MeasurableSet (E i)) (cp : 0 < c) (Cp : 0 < C)
    (lo : ∀ i, c * coeffAt i ≤ μ.real (E i))
    (pair : ∀ i j : ℕ, i ≤ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * coeffAt (j-i)) :
    0 < μ.real (limsup E atTop) := by
  let U := fun m => ⋃ i : ℕ, E (m+i)
  have ant : Antitone U := by
    intro m n le
    refine iUnion_subset fun i => ?_
    have eq : n+i = m+(n+i-m) := by omega
    exact subset_iUnion_of_subset (n+i-m) (by rw [← eq])
  have eq : limsup E atTop = ⋂ m, U m := by
    ext ω
    rw [mem_limsup_iff_frequently_mem,frequently_atTop,mem_iInter]
    constructor
    · intro h m
      obtain ⟨n,le,x⟩ := h m
      exact mem_iUnion.mpr ⟨n-m,by rwa [Nat.add_sub_of_le le]⟩
    intro h m
    obtain ⟨i,x⟩ := mem_iUnion.mp (h m)
    exact ⟨m+i,Nat.le_add_right ..,x⟩
  have m (n : ℕ) : MeasurableSet (U n) := MeasurableSet.iUnion fun _ => mE _
  have t := tendsto_measure_iInter_atTop (fun n => (m n).nullMeasurableSet) ant
    ⟨0,measure_ne_top μ _⟩
  rw [eq]
  apply lt_of_lt_of_le (by positivity : 0 < 1^2/(4*C/c))
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp t)
    (Eventually.of_forall (tail_positive mE cp Cp lo pair))

#print axioms frequent_positive
end KiwiLean.S0005.Cut
