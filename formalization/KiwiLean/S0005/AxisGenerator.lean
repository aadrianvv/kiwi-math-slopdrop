import KiwiLean.S0005.AxisCorrelation

/-! S0005. The scalar extraction needs only ordinary occupation
scaling and weak compensation against past occupation products. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Set Data Filter KiwiLean.S0005.Axis.Jet
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r x : ℝ → Ω → ℝ} {d : ℕ}

namespace Scaled
variable (h : Scaled μ r x)
include h

theorem unit_test : Correlation μ r x 0 (fun _ => 1) where
  mem := memLp_const _
  mean := by simp
  raw l a I t ht := by simpa using h.scale l a I t ht.1 ht.2

private theorem B_raw (d : ℕ) (i : Mode) (l : Test) (a : Mode) (I : List Factor)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ ω, (atTime r x t).B d i ω * (atTime r x t).raw l a I ω ∂μ) =
      (∫ ω, (atTime r x t).raw l (i.up.plus a) I ω ∂μ) -
      lap d i (∫ ω, (atTime r x t).raw l a ((.one,i)::I) ω ∂μ)
        (∫ ω, (atTime r x t).raw l a ((.axis,i)::I) ω ∂μ)
        (∫ ω, (atTime r x t).raw l a ((.belt,i)::I) ω ∂μ) := by
  have b (j : Mode) (J : List Factor) :
      Expect μ ((atTime r x t).raw l j J) (∫ ω, (atTime r x t).raw l j J ω ∂μ) :=
    ⟨(h.raw_mem _ _ _ (Ioc_subset_Icc_self ht)).integrable (by norm_num),rfl⟩
  have z := (b (i.up.plus a) I).minus
    ((b a ((.one,i)::I)).lap (b a ((.axis,i)::I)) (b a ((.belt,i)::I)) d i)
  refine (integral_congr_ae ?_).trans z.eq
  filter_upwards with ω
  simp only [B,D,Data.raw,←Data.endpoint_mul,Jet.prod,List.map_cons,List.prod_cons,occ,lap]
  ring

theorem B_test (c : Compensated μ r x d) (i : Mode) :
    Correlation μ r x (i.p+1) ((path r x).B d i) where
  mem := ((h.A_mem i.up).sub (h.D_mem d i)).mono_exponent (by norm_num)
  mean := by rw [c.mean,mul_zero]
  raw l a I t ht := by
    rw [c.raw i l a I ht,h.B_raw d i l a I ht]
    change _ = _ * (∫ ω, (atTime r x 1).B d i ω * (atTime r x 1).raw l a I ω ∂μ)
    rw [h.B_raw d i l a I ⟨zero_lt_one,le_rfl⟩]
    have e (k : Test) : deg a ((k,i)::I) = i.p+1+deg a I := by
      simp only [deg,mass,List.map_cons,List.sum_cons]
      omega
    rw [h.scale _ _ _ t ht.1 ht.2,h.scale _ _ _ t ht.1 ht.2,
      h.scale _ _ _ t ht.1 ht.2,h.scale _ _ _ t ht.1 ht.2]
    simp only [show deg (i.up.plus a) I = i.p+1+deg a I by
      simp [deg,Mode.plus,Mode.up,add_assoc],e,atTime_one,lap]
    ring

omit [IsProbabilityMeasure μ] in
theorem prod_mem (I : List Factor) : MemLp (Jet.prod (path r x) I) 2 μ := by
  have e : Jet.prod (path r x) I = (atTime r x 1).raw .one Mode.unit I := by
    funext ω
    rw [raw,endpoint_one,A_unit,one_mul]
    rfl
  rw [e]
  exact h.raw_mem _ _ _ ⟨zero_le_one,le_rfl⟩

theorem test_centered {X : Ω → ℂ} {n : ℕ} (v : Correlation μ r x n X) (I : List Factor) :
    Expect μ (fun ω => X ω * varD (path r x) I ω - n * (X ω * Jet.prod (path r x) I ω)) 0 := by
  have p : Integrable (fun ω => X ω * Jet.prod (path r x) I ω) μ :=
    v.mem.integrable_mul (h.prod_mem I)
  have w : Integrable (fun ω => X ω * variation (path r x) I ω) μ :=
    v.mem.integrable_mul ((Terms.variation_terms I).mem h (s := 1) ⟨zero_le_one,le_rfl⟩)
  have eq (ω : Ω) : X ω * varD (path r x) I ω - n * (X ω * Jet.prod (path r x) I ω) =
      X ω * variation (path r x) I ω - ((n + mass I : ℕ):ℂ) * (X ω * Jet.prod (path r x) I ω) := by
    rw [variation_eq,Nat.cast_add]
    ring
  simp_rw [eq]
  refine ⟨w.sub (p.const_mul _),?_⟩
  rw [integral_sub w (p.const_mul _),integral_const_mul,v.relation h,sub_self]

theorem var_centered (I : List Factor) : Expect μ (varD (path r x) I) 0 := by
  simpa only [one_mul,Nat.cast_zero,zero_mul,sub_zero] using h.test_centered h.unit_test I

theorem rawDynkin (c : Compensated μ r x d) : RawDynkin μ (path r x) d where
  toRegular := h.toRegular
  nonzero := h.nonzero
  unit I := by
    have v := h.var_centered I
    have e (ω : Ω) : (mono (path r x) d Mode.unit I ω).drift = varD (path r x) I ω := by
      simp [mono,generator,show Mode.unit.p = 0 from rfl,show Mode.unit.k = 0 from rfl]
    simp only [Centered,e]
    exact ⟨v.int,v.eq⟩
  up i I := by
    have u := h.test_centered (h.B_test c i) I
    have v := u.plus ((h.var_centered ((.one,i)::I)).lap (h.var_centered ((.axis,i)::I))
      (h.var_centered ((.belt,i)::I)) d i)
    rw [show lap d i 0 0 0 = 0 by simp [lap],add_zero] at v
    have e : (fun ω => (mono (path r x) d i.up I ω).drift) =ᵐ[μ]
        fun ω => (path r x).B d i ω * varD (path r x) I ω -
          ((i.p+1:ℕ):ℂ) * ((path r x).B d i ω * Jet.prod (path r x) I ω) +
          lap d i (varD (path r x) ((.one,i)::I) ω) (varD (path r x) ((.axis,i)::I) ω)
            (varD (path r x) ((.belt,i)::I) ω) := by
      filter_upwards [h.nonzero] with ω nz
      have n : (path r x).R ω ≠ 0 := nz
      simp only [mono,B,D,varD,occ,endpoint_one,show i.up.p = i.p+1 from rfl,Nat.cast_add,Nat.cast_one]
      rw [←rho_up _ i _ n]
      have g := generator_eq (path r x) d i ω
      rw [←rho_up _ i _ n] at g
      unfold lap at g ⊢
      linear_combination Jet.prod (path r x) I ω * g
    exact ⟨v.int.congr e.symm,(integral_congr_ae e).trans v.eq⟩

theorem moments (c : Compensated μ r x d) : Moments μ (path r x) d :=
  (h.rawDynkin c).moments

end Scaled
#print axioms Scaled.moments
end KiwiLean.S0005.Axis
