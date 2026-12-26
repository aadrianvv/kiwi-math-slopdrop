import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Marginals of a finite sample and the law of iid signed offsets
in a bounded window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open ProbabilityTheory

namespace Arrangement

variable {α β Ω : Type*} [Fintype α] [Fintype β] [MeasurableSpace Ω]

def iid (α : Type*) [Fintype α] (P : Measure Ω) : Measure (α → Ω) :=
  Measure.pi (fun _ : α => P)

instance iid_prob (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure (iid α P) := by
  unfold iid; infer_instance

lemma subfamily (P : Measure Ω) [IsProbabilityMeasure P] {f : β → α} (e : Function.Injective f) :
    MeasurePreserving (fun w : α → Ω => fun i => w (f i)) (iid α P) (iid β P) := by
  have E : iIndepFun (fun i (w : α → Ω) => w i) (iid α P) :=
    iIndepFun_pi (μ := fun _ => P) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have L := E.precomp e
  have K := L.map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply _),K.trans ?_⟩
  apply congrArg Measure.pi
  funext i
  exact (measurePreserving_eval (fun _ : α => P) (f i)).map_eq

variable {T : ℝ}

def offsetLaw (T : ℝ) :=
  ENNReal.ofReal (1/(2*T)) • volume.restrict (Icc (-T) T)

lemma offset_prob (p : 0 < T) : IsProbabilityMeasure (offsetLaw T) := by
  constructor
  rw [offsetLaw,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,
    smul_eq_mul,←ENNReal.ofReal_mul (by positivity),show 1/(2*T)*(T- -T)=1 by field_simp;ring,
    ENNReal.ofReal_one]

lemma iid_offsets (p : 0 < T) : iid α (offsetLaw T) =
    (ENNReal.ofReal (1/(2*T)))^(Fintype.card α) •
      (volume : Measure (α → ℝ)).restrict (univ.pi fun _ => Icc (-T) T) := by
  let inst := offset_prob p
  apply Measure.pi_eq
  intro s h
  change (_ • (Measure.pi (fun _ : α => (volume : Measure ℝ))).restrict _) _ = _
  rw [Measure.restrict_pi_pi,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [offsetLaw,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]

lemma offset_absolute (p : 0 < T) :
    iid α (offsetLaw T) ≪ (volume : Measure (α → ℝ)) := by
  intro S h
  rw [iid_offsets p,Measure.smul_apply,smul_eq_mul]
  exact mul_eq_zero_of_right _ (Measure.restrict_le_self _ |>.trans_eq h |>.antisymm bot_le)

end Arrangement
end KiwiLean.S0003
