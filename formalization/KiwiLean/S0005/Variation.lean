import KiwiLean.S0005.ModeDerivation
import KiwiLean.S0005.RawMoments

/-! S0005. The product rule for ordinary time integrals. We use
Fubini on the two triangles of a square, so continuity at zeros
of the path is unnecessary. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Jet
set_option autoImplicit false

theorem split_time {g : ℝ → ℂ} {s t : ℝ} (hg : IntegrableOn g (Icc 0 t))
    (hs : s ∈ Icc 0 t) :
    (∫ u in Icc (0:ℝ) s, g u) + (∫ u in Icc s t, g u) = ∫ u in Icc (0:ℝ) t, g u := by
  rw [integral_Icc_eq_integral_Ioc (x := s),←setIntegral_union
    (by exact disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2) measurableSet_Ioc
    (hg.mono_set (Icc_subset_Icc le_rfl hs.2))
    (hg.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 le_rfl))),
    Icc_union_Ioc_eq_Icc hs.1 hs.2]

theorem time_product {f g : ℝ → ℂ} {t : ℝ} (hf : IntegrableOn f (Icc 0 t))
    (hg : IntegrableOn g (Icc 0 t)) :
    (∫ s in Icc (0:ℝ) t, f s) * (∫ s in Icc (0:ℝ) t, g s) =
      ∫ s in Icc (0:ℝ) t, f s * (∫ u in Icc (0:ℝ) s, g u) +
        (∫ u in Icc (0:ℝ) s, f u) * g s := by
  let V := volume.restrict (Icc (0:ℝ) t)
  let F : ℝ × ℝ → ℂ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => f p.1 * g p.2)
  have i : Integrable F (V.prod V) :=
    (Integrable.mul_prod hf hg).indicator (measurableSet_le measurable_fst measurable_snd)
  have a : (fun s => ∫ u, F (s,u) ∂V) =ᵐ[V] fun s => f s * ∫ u in Icc s t, g u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    have e : Ici s ∩ Icc (0:ℝ) t = Icc s t :=
      Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
    change (∫ u, (Ici s).indicator (fun u => f s * g u) u ∂V) = _
    unfold V
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      e,integral_const_mul]
  have b : (fun s => ∫ u, F (u,s) ∂V) =ᵐ[V] fun s => (∫ u in Icc (0:ℝ) s, f u) * g s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    have e : Iic s ∩ Icc (0:ℝ) t = Icc 0 s :=
      Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
    change (∫ u, (Iic s).indicator (fun u => f u * g s) u ∂V) = _
    unfold V
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      e,integral_mul_const]
  have eq := (integral_congr_ae a).symm.trans
    ((integral_prod F i).symm.trans ((integral_prod_symm F i).trans (integral_congr_ae b)))
  have d := i.integral_prod_left.congr a
  have r := i.integral_prod_right.congr b
  have l : Integrable (fun s => f s * ∫ u in Icc (0:ℝ) s, g u) V := by
    apply ((Integrable.mul_const hf (∫ u in Icc (0:ℝ) t, g u)).sub d).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    rw [Pi.sub_apply,←split_time hg hs,mul_add,add_sub_cancel_right]
  rw [integral_add l r,←eq,←integral_add l d,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
  rw [←split_time hg hs,mul_add]

variable {Ω : Type*}

def weight (I : List Mode) := (I.map (fun i => i.p+1)).sum

def variation (o : Observations Ω) : List Mode → Ω → ℂ
  | [], _ => 0
  | i :: I, ω => o.A i ω * prod o I ω + o.U i ω * variation o I ω

theorem variation_eq (o : Observations Ω) (I : List Mode) (ω : Ω) :
    varD o I ω = variation o I ω - weight I * prod o I ω := by
  induction I with
  | nil => simp [varD,variation,weight]
  | cons i I ih =>
    rw [varD,variation,ih]
    simp only [weight,Jet.prod,List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add,Nat.cast_one]
    ring

inductive Terms : ℕ → (Observations Ω → Ω → ℂ) → Prop
  | zero (n : ℕ) : Terms n (fun _ _ => 0)
  | raw (a : Mode) (I : List Mode) : Terms (a.deg I + 1) (fun o => o.raw a I)
  | add {n : ℕ} {f g : Observations Ω → Ω → ℂ} : Terms n f → Terms n g →
      Terms n (fun o ω => f o ω + g o ω)

namespace Terms

theorem times_U {n : ℕ} {f : Observations Ω → Ω → ℂ} (t : Terms n f) (i : Mode) :
    Terms (i.p+1+n) (fun o ω => o.U i ω * f o ω) := by
  induction t with
  | zero => simp only [mul_zero]; exact .zero _
  | raw a I =>
    rw [show i.p+1+(a.deg I + 1) = a.deg (i::I) + 1 by simp [Mode.deg]; omega,
      show (fun o : Observations Ω => fun ω => o.U i ω * o.raw a I ω) =
        (fun o => o.raw a (i::I)) by
          funext o ω; simp [Observations.raw,mul_left_comm]]
    exact .raw ..
  | add _ _ p q => simp_rw [mul_add]; exact .add p q

theorem variation_terms (I : List Mode) :
    Terms (weight I) (fun o : Observations Ω => variation o I) := by
  induction I with
  | nil => exact .zero _
  | cons i I ih =>
    have e : weight (i::I) = i.p+1+weight I := by simp [weight]
    rw [e]
    apply Terms.add _ (ih.times_U i)
    rw [show i.p+1+weight I = i.deg I + 1 by unfold Mode.deg weight; omega]
    exact .raw i I

end Terms
def Observations.B (o : Observations Ω) (i : Mode) (ω : Ω) : ℂ :=
  o.A i.up ω - i.lap * o.U i ω

def Compensated [MeasurableSpace Ω] (μ : Measure Ω) (W : ℝ → Ω → ℂ) :=
  ∀ (i a : Mode) (I : List Mode) {s : ℝ}, s ∈ Icc (0:ℝ) 1 →
    (∫ ω, (Observations.path W).B i ω * (Observations.atTime W s).raw a I ω ∂μ) =
      ∫ ω, (Observations.atTime W s).B i ω * (Observations.atTime W s).raw a I ω ∂μ

#print axioms time_product
#print axioms Terms.variation_terms
end KiwiLean.S0005
