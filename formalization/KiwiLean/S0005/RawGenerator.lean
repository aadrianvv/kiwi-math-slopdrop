import KiwiLean.S0005.ScaledTest
import KiwiLean.S0005.BrownianScale

/-! S0005. The constant observable and the compensated terminal
observable give the two scaling tests. Together they imply the
full drift identity for products of ordinary occupation integrals. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Jet Observations Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ}

namespace Brownian
variable (h : Brownian μ W)
include h

theorem unit_test : ScaledTest μ W 0 (fun _ => 1) where
  mem := memLp_const _
  mean := by simp
  raw a I t ht := by simpa using h.scale a I t ht.1 ht.2

private theorem B_raw (i a : Mode) (I : List Mode) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ ω, (atTime W t).B i ω * (atTime W t).raw a I ω ∂μ) =
      (∫ ω, (atTime W t).raw (i.up.plus a) I ω ∂μ) -
      i.lap * ∫ ω, (atTime W t).raw a (i::I) ω ∂μ := by
  rw [←integral_const_mul,←integral_sub (h.raw_int _ _ (Ioc_subset_Icc_self ht))
    ((h.raw_int _ _ (Ioc_subset_Icc_self ht)).const_mul _)]
  apply integral_congr_ae
  filter_upwards [h.nonzero ht.1 ht.2] with ω nz
  have e : (atTime W t).A (i.up.plus a) ω = (atTime W t).A i.up ω * (atTime W t).A a ω :=
    (i.up.H_mul a nz).symm
  simp only [B,raw,e,List.map_cons,List.prod_cons]
  ring

theorem B_test (c : Compensated μ W) (i : Mode) :
    ScaledTest μ W (i.p+1) ((path W).B i) where
  mem := ((h.regular.terminal i.up).sub ((h.regular.occupation i).const_mul
    (i.lap:ℂ))).mono_exponent (by norm_num)
  mean := by
    have e := c i Mode.unit [] (s := 0) ⟨le_rfl,zero_le_one⟩
    simp only [raw,List.map_nil,List.prod_nil,mul_one,
      show ∀ ω, (atTime W 0).A Mode.unit ω = 1 from fun _ => Mode.unit_H _] at e
    rw [e]
    have z : ((atTime W 0).B i) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [h.start] with ω eq
      simp [B,A,atTime,Mode.H,Mode.up,harmonic,eq]
    rw [integral_congr_ae z,integral_zero,mul_zero]
  raw a I t ht := by
    rw [c i a I (Ioc_subset_Icc_self ht),h.B_raw i a I ht]
    change _ = _ * (∫ ω, (atTime W 1).B i ω * (atTime W 1).raw a I ω ∂μ)
    rw [h.B_raw i a I ⟨zero_lt_one,le_rfl⟩,h.scale _ _ t ht.1 ht.2,h.scale _ _ t ht.1 ht.2,
      show (i.up.plus a).deg I = i.p+1+a.deg I by simp [Mode.deg,Mode.plus,Mode.up,add_assoc],
      show a.deg (i::I) = i.p+1+a.deg I by simp [Mode.deg]; omega]
    change _ = _ * ((∫ ω, (path W).raw (i.up.plus a) I ω ∂μ) -
      i.lap * ∫ ω, (path W).raw a (i::I) ω ∂μ)
    ring

theorem prod_mem (I : List Mode) : MemLp (Jet.prod (path W) I) 2 μ := by
  have e : Jet.prod (path W) I = (atTime W 1).raw Mode.unit I := by
    funext ω
    rw [raw,show (atTime W 1).A Mode.unit ω = 1 from Mode.unit_H _,one_mul]
    rfl
  rw [e]
  exact h.raw_mem _ _ ⟨zero_le_one,le_rfl⟩

theorem test_centered {X : Ω → ℂ} {d : ℕ} (v : ScaledTest μ W d X) (I : List Mode) :
    Expect μ (fun ω => X ω * varD (path W) I ω - d * (X ω * Jet.prod (path W) I ω)) 0 := by
  have p : Integrable (fun ω => X ω * Jet.prod (path W) I ω) μ :=
    v.mem.integrable_mul (h.prod_mem I)
  have w : Integrable (fun ω => X ω * variation (path W) I ω) μ :=
    v.mem.integrable_mul ((Terms.variation_terms I).mem h (s := 1) ⟨zero_le_one,le_rfl⟩)
  have eq (ω : Ω) : X ω * varD (path W) I ω - d * (X ω * Jet.prod (path W) I ω) =
      X ω * variation (path W) I ω - ((d + weight I : ℕ):ℂ) * (X ω * Jet.prod (path W) I ω) := by
    rw [variation_eq,Nat.cast_add]
    ring
  simp_rw [eq]
  refine ⟨w.sub (p.const_mul _),?_⟩
  rw [integral_sub w (p.const_mul _),integral_const_mul,v.relation h,sub_self]

theorem var_centered (I : List Mode) : Expect μ (varD (path W) I) 0 := by
  simpa only [one_mul,Nat.cast_zero,zero_mul,sub_zero] using h.test_centered h.unit_test I

theorem rawDynkin (c : Compensated μ W) : RawDynkin μ (path W) where
  toRegular := h.regular
  unit I := by
    have v := h.var_centered I
    have e (ω : Ω) : (mono (path W) Mode.unit I ω).drift = varD (path W) I ω := by
      simp [mono,show Mode.unit.p = 0 from rfl,show Mode.unit.k = 0 from rfl,
        show (path W).A Mode.unit ω = 1 from Mode.unit_H _]
    simp only [Centered,e]
    exact ⟨v.int,v.eq⟩
  up i I := by
    have u := h.test_centered (h.B_test c i) I
    have v := u.plus ((h.var_centered (i::I)).times i.lap)
    rw [mul_zero,add_zero] at v
    have e : (fun ω => (mono (path W) i.up I ω).drift) =ᵐ[μ]
        fun ω => (path W).B i ω * varD (path W) I ω -
          ((i.p+1:ℕ):ℂ) * ((path W).B i ω * Jet.prod (path W) I ω) +
          i.lap * varD (path W) (i::I) ω := by
      filter_upwards [h.regular.nonzero] with ω nz
      rw [mono,B,varD,←rho_up _ i _ nz]
      simp only [show i.up.p = i.p+1 from rfl,show i.up.k = i.k from rfl,Mode.lap]
      push_cast
      ring
    exact ⟨v.int.congr e.symm,(integral_congr_ae e).trans v.eq⟩

theorem dynkin_of_compensated (c : Compensated μ W) : DynkinMoments μ (path W) :=
  (h.rawDynkin c).moments

end Brownian
#print axioms Brownian.dynkin_of_compensated
end KiwiLean.S0005
