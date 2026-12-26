import KiwiLean.S0003.GridMoments
import Mathlib.Data.Fintype.CardEmbedding
/-! Compute the ordered factorial moments from one original sample, with
zero charge on repeated indices.  No independence of simultaneous events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset MeasureTheory
def orderedEvent {I Ω:Type*} {k:ℕ} (E:I→Set Ω) (w:Fin k→I) : Set Ω :=
  {z | Function.Injective w ∧ ∀j, z ∈ E (w j)}

theorem ordered_meas {I Ω:Type*} [MeasurableSpace Ω] {k:ℕ} (E:I→Set Ω)
    (H:∀j,MeasurableSet (E j)) (w:Fin k→I) : MeasurableSet (orderedEvent E w) := by
  by_cases h:Function.Injective w
  · have eq:orderedEvent E w = ⋂j,E (w j) := by ext z;simp [orderedEvent,h]
    exact eq ▸ MeasurableSet.iInter (fun j => H (w j))
  · have eq:orderedEvent E w=∅ := by ext z;simp [orderedEvent,h]
    exact eq ▸ MeasurableSet.empty

theorem ordered_sample_census {I Ω:Type*} [Fintype I] (E:I→Set Ω) (k:ℕ) (z:Ω) :
    ∑w:Fin k→I,(orderedEvent E w).indicator (fun _ : Ω => (1:ℝ)) z =
      k.factorial * ((cellCount univ E z).choose k : ℝ) := by
  classical
  let t:=univ.filter fun i=>z∈E i
  let V:=univ.filter fun w:Fin k→I=>z∈orderedEvent E w
  have P(w:V):Function.Injective w.val ∧ ∀j,z∈E (w.val j) := (mem_filter.mp w.property).2
  have e:V ≃ (Fin k ↪ t) := {
    toFun := fun w => ⟨fun j=>⟨w.val j,mem_filter.mpr ⟨mem_univ _,(P w).2 j⟩⟩,
      fun i j eq=>(P w).1 (congrArg Subtype.val eq)⟩
    invFun := fun f => ⟨fun j=>(f j).val,mem_filter.mpr ⟨mem_univ _,
      fun _ _ eq=>f.injective (Subtype.ext eq),fun j=>(mem_filter.mp (f j).property).2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>Function.Embedding.ext (fun _=>rfl) }
  have card : V.card=k.factorial*t.card.choose k := by
    simpa only [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose] using Fintype.card_congr e
  calc
    _ = (V.card:ℝ) := by simp only [Set.indicator_apply,Finset.sum_boole,V]
    _ = _ := by exact_mod_cast card

theorem genuine_ordered_factorial {I Ω:Type*} [Fintype I] [MeasurableSpace Ω]
    (μ:Measure Ω) [IsFiniteMeasure μ] (E:I→Set Ω) (h:∀j,MeasurableSet (E j)) (k:ℕ) :
    ∑w:Fin k→I, μ.real (orderedEvent E w) = k.factorial * binomMoment μ (cellCount univ E) k := by
  classical
  have hi (w:Fin k→I):Integrable ((orderedEvent E w).indicator (fun _ : Ω=>(1:ℝ))) μ :=
    (integrable_const 1).indicator (ordered_meas E h w)
  calc
    _ = ∑w:Fin k→I, ∫z,(orderedEvent E w).indicator (fun _ : Ω=>(1:ℝ)) z ∂μ := by
      apply Finset.sum_congr rfl
      intro w _
      simpa only [smul_eq_mul,mul_one] using (integral_indicator_const (μ:=μ) (1:ℝ) (ordered_meas E h w)).symm
    _ = _ := by
      rw [←integral_finsetSum _ (fun w _=>hi w)]
      simp_rw [ordered_sample_census]
      rw [integral_const_mul]
      rfl

#print axioms ordered_sample_census
#print axioms genuine_ordered_factorial
end KiwiLean.S0003
