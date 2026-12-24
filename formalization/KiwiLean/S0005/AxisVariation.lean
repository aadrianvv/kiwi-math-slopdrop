import KiwiLean.S0005.AxisDerivation
import KiwiLean.S0005.VariationPath

/-! S0005. The scalar occupation monomials have absolutely continuous
variation, with each differentiated term one degree lower. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Set Data Filter KiwiLean.S0005.Axis.Jet
set_option autoImplicit false

variable {Ω : Type*}

def variation (o : Data Ω) : List Factor → Ω → ℂ
  | [], _ => 0
  | i :: I, ω => o.endpoint i.1 i.2 ω * prod o I ω + o.occ i.1 i.2 ω * variation o I ω

theorem variation_eq (o : Data Ω) (I : List Factor) (ω : Ω) :
    varD o I ω = variation o I ω - mass I * prod o I ω := by
  induction I with
  | nil => simp [varD,variation,mass]
  | cons i I ih =>
    rw [varD,variation,ih]
    simp only [mass,Jet.prod,List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add,Nat.cast_one]
    ring

inductive Terms : ℕ → (Data Ω → Ω → ℂ) → Prop
  | zero (n : ℕ) : Terms n (fun _ _ => 0)
  | raw (t : Test) (a : Mode) (I : List Factor) : Terms (deg a I + 1) (fun o => o.raw t a I)
  | add {n : ℕ} {f g : Data Ω → Ω → ℂ} : Terms n f → Terms n g →
      Terms n (fun o ω => f o ω + g o ω)

namespace Terms

theorem times_U {n : ℕ} {f : Data Ω → Ω → ℂ} (t : Terms n f) (i : Factor) :
    Terms (i.2.p+1+n) (fun o ω => o.occ i.1 i.2 ω * f o ω) := by
  induction t with
  | zero => simp only [mul_zero]; exact .zero _
  | raw t a I =>
    rw [show i.2.p+1+(deg a I + 1) = deg a (i::I) + 1 by simp [deg,mass]; omega,
      show (fun o : Data Ω => fun ω => o.occ i.1 i.2 ω * o.raw t a I ω) =
        (fun o => o.raw t a (i::I)) by
          funext o ω; simp [Data.raw,Jet.prod,mul_left_comm]]
    exact .raw ..
  | add _ _ p q => simp_rw [mul_add]; exact .add p q

theorem variation_terms (I : List Factor) :
    Terms (mass I) (fun o : Data Ω => variation o I) := by
  induction I with
  | nil => exact .zero _
  | cons i I ih =>
    have e : mass (i::I) = i.2.p+1+mass I := by simp [mass]
    rw [e]
    apply Terms.add _ (ih.times_U i)
    rw [show i.2.p+1+mass I = deg i.2 I + 1 by unfold deg mass; omega]
    exact .raw i.1 i.2 I

end Terms
variable [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r x : ℝ → Ω → ℝ}

namespace Terms

variable {n : ℕ} {f : Data Ω → Ω → ℂ}

theorem mem (v : Terms n f) (h : Scaled μ r x) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (f (atTime r x s)) 2 μ := by
  induction v with
  | zero => exact memLp_const _
  | raw t a I => exact h.raw_mem t a I hs
  | add _ _ u v => exact u.add v

theorem mem_prod (v : Terms n f) (h : Scaled μ r x) :
    MemLp (fun p : ℝ × Ω => f (atTime r x p.1) p.2) 2 (clockMeasure.prod μ) := by
  induction v with
  | zero => exact memLp_const _
  | raw t a I => exact h.raw_prod t a I
  | add _ _ u v => exact u.add v

theorem path_int (v : Terms n f) (h : Scaled μ r x) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s => f (atTime r x s) ω) (Icc (0:ℝ) 1) :=
  ((v.mem_prod h).integrable (by norm_num)).prod_left_ae

end Terms

namespace Scaled
variable (h : Scaled μ r x)
include h

theorem occupation_prod (I : List Factor) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
      Jet.prod (atTime r x t) I ω =
       (if I = [] then 1 else 0) + ∫ s in Icc (0:ℝ) t, variation (atTime r x s) I ω := by
  classical
  induction I with
  | nil => simp [Jet.prod,variation]
  | cons i I ih =>
    filter_upwards [ih,(Terms.variation_terms (Ω := Ω) (i::I)).path_int h,(Terms.variation_terms I).path_int h,
      (Terms.raw (Ω := Ω) i.1 i.2 []).path_int h] with ω b v j k
    simp only [Data.raw,Jet.prod,List.map_nil,List.prod_nil,mul_one] at k
    intro t ht
    have d := Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl ht.2
    have k' := k.mono_set d
    have j' := j.mono_set d
    have u (s : ℝ) :
        (atTime r x s).occ i.1 i.2 ω = ∫ y in Icc (0:ℝ) s, (atTime r x y).endpoint i.1 i.2 ω := Data.occ_time ..
    rw [show Jet.prod (atTime r x t) (i::I) ω =
      (atTime r x t).occ i.1 i.2 ω * Jet.prod (atTime r x t) I ω by simp [Jet.prod],b t ht,u,
      mul_add,time_product k' j',←integral_mul_const]
    have w : IntegrableOn (fun s => (atTime r x s).endpoint i.1 i.2 ω *
        (if I = [] then (1:ℂ) else 0)) (Icc (0:ℝ) t) := k'.mul_const _
    have e (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
        (atTime r x s).endpoint i.1 i.2 ω * (if I = [] then 1 else 0) +
        ((atTime r x s).endpoint i.1 i.2 ω * (∫ y in Icc (0:ℝ) s, variation (atTime r x y) I ω) +
        (∫ y in Icc (0:ℝ) s, (atTime r x y).endpoint i.1 i.2 ω) * variation (atTime r x s) I ω) =
        variation (atTime r x s) (i::I) ω := by
      rw [variation,b s (d hs),u,mul_add,add_assoc]
    simp only [List.cons_ne_nil,ite_false,zero_add]
    have eq := integral_congr_ae (μ := volume.restrict (Icc (0:ℝ) t))
      ((ae_restrict_mem measurableSet_Icc).mono e)
    rw [←eq,integral_add w]
    apply Integrable.congr (f := fun s =>
      variation (atTime r x s) (i::I) ω - (atTime r x s).endpoint i.1 i.2 ω * (if I = [] then 1 else 0))
    · exact (v.mono_set d).sub w
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    rw [←e s hs,add_sub_cancel_left]

end Scaled
#print axioms Scaled.occupation_prod
end KiwiLean.S0005.Axis
