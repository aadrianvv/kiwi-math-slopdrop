import KiwiLean.S0012.GaltonWatson
import Mathlib.Analysis.SpecificLimits.Basic

/-! A positive-probability property occurs somewhere almost surely for
offspring at least two. The fixed, incomparable addresses 1,01,001,… make
this upgrade independent of stopping-time and population-limit theorems. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KiwiLean.S0012

def comb : ℕ → Address
  | 0 => [1]
  | n+1 => 0 :: comb n

private theorem comb_prefix_code (m n : ℕ) (u v : Address)
    (h : comb m ++ u = comb n ++ v) : m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl, List.append_cancel_left h⟩
    | succ n => simp [comb] at h
  | succ m ih =>
    cases n with
    | zero => simp [comb] at h
    | succ n =>
      have hh := ih n (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem comb_inj : Function.Injective (fun p : ℕ × Address => comb p.1 ++ p.2) := by
  rintro ⟨m,u⟩ ⟨n,v⟩ h
  rcases comb_prefix_code m n u v h with ⟨rfl,rfl⟩
  rfl

theorem comb_legal (T : Tree) (hT : ∀ w, 2 ≤ T w) (n : ℕ) : Legal T (comb n) := by
  induction n generalizing T with
  | zero =>
    exact ⟨lt_of_lt_of_le (by decide : 1 < 2) (hT []), trivial⟩
  | succ n ih =>
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (hT []), ih (below T [0]) (fun w => hT _)⟩

theorem comb_forest_preserving (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun T => fun n => below T (comb n)) (gw ν)
      (Measure.infinitePi (fun _ : ℕ => gw ν)) where
  measurable := measurable_pi_iff.mpr (fun n => measurable_below _)
  map_eq := by
    let f := fun T : Tree => fun p : ℕ × Address => T (comb p.1 ++ p.2)
    have h : (gw ν).map f = Measure.infinitePi (fun _ : ℕ × Address => ν) :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address => ν) comb_inj
    have hf : Measurable f := measurable_pi_iff.mpr (fun p => measurable_pi_apply _)
    change (gw ν).map ((MeasurableEquiv.curry ℕ Address ℕ) ∘ f) = _
    rw [← Measure.map_map (MeasurableEquiv.curry ℕ Address ℕ).measurable hf, h]
    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Address) => ν)

theorem ae_some_comb (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {A : Set Tree} (hA : MeasurableSet A) (hpos : 0 < gw ν A) :
    ∀ᵐ T ∂gw ν, ∃ n, below T (comb n) ∈ A := by
  let μ := gw ν
  let E := {T : Tree | ¬ ∃ n, below T (comb n) ∈ A}
  have hh (n : ℕ) : μ E ≤ μ Aᶜ ^ n := by
    let C : Set (ℕ → Tree) := (Finset.range n : Set ℕ).pi (fun _ => Aᶜ)
    have hC : MeasurableSet C := MeasurableSet.pi (Finset.range n).countable_toSet
      (fun _ _ => hA.compl)
    calc
      μ E ≤ μ ((fun T => fun i => below T (comb i)) ⁻¹' C) := by
        apply measure_mono; intro T hT i _ hx; exact hT ⟨i,hx⟩
      _ = Measure.infinitePi (fun _ : ℕ => μ) C :=
        (comb_forest_preserving ν).measure_preimage hC.nullMeasurableSet
      _ = _ := by
        unfold C; rw [Measure.infinitePi_pi _ (fun _ _ => hA.compl)]; simp
  have hc : μ Aᶜ < 1 := by
    rw [prob_compl_eq_one_sub hA]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) hpos.ne'
  apply ae_iff.mpr
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) hh) bot_le

theorem ae_legal_some_descendant (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, 2 ≤ z) {A : Set Tree} (hA : MeasurableSet A) (ha : 0 < gw ν A) :
    ∀ᵐ T ∂gw ν, ∃ v, Legal T v ∧ below T v ∈ A := by
  have hz : ∀ᵐ T ∂gw ν, ∀ w, 2 ≤ T w := by
    apply ae_all_iff.mpr; intro w
    exact (measurePreserving_eval_infinitePi (fun _ : Address => ν) w).quasiMeasurePreserving.tendsto_ae hν
  filter_upwards [hz, ae_some_comb ν hA ha] with T ht ⟨n,hn⟩
  exact ⟨comb n, comb_legal T ht n, hn⟩

#print axioms KiwiLean.S0012.ae_legal_some_descendant
end KiwiLean.S0012
