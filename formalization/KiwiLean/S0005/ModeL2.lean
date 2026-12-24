import KiwiLean.S0005.ModeDecay

/-! S0005. Convert bounds for scalar moments to estimates on L²
random variables. The two terminal correction terms and their product
will vanish on division by the increasing frequency scales. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

namespace DynkinMoments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Observations Ω} (h : DynkinMoments μ o)

omit [IsProbabilityMeasure μ] in
private theorem fourth_mul {f g : Ω → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω => f ω * g ω) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact hf.mul hg

def AM (a i : Mode) : Lp ℂ 2 μ :=
  (fourth_mul (h.terminal a) (h.M_mem i)).toLp _
def AA (a i : Mode) : Lp ℂ 2 μ :=
  (fourth_mul (h.terminal a) (h.terminal i)).toLp _
def R (i j : Mode) : Lp ℂ 2 μ :=
  (i.link j : ℂ)⁻¹ • (h.residual_mem i j).toLp _

omit [IsProbabilityMeasure μ] in
theorem AM_ae (a i : Mode) : ⇑(h.AM a i) =ᵐ[μ] fun ω => o.A a ω * o.M i ω :=
  MemLp.coeFn_toLp _
omit [IsProbabilityMeasure μ] in
theorem AA_ae (a i : Mode) : ⇑(h.AA a i) =ᵐ[μ] fun ω => o.A a ω * o.A i ω :=
  MemLp.coeFn_toLp _
theorem R_ae (i j : Mode) : ⇑(h.R i j) =ᵐ[μ] fun ω =>
    (i.link j : ℂ)⁻¹ * o.residual i j ω := by
  filter_upwards [Lp.coeFn_smul (i.link j : ℂ)⁻¹ ((h.residual_mem i j).toLp _),
    (h.residual_mem i j).coeFn_toLp] with ω a b
  rw [R,a,Pi.smul_apply,smul_eq_mul,b]

omit [IsProbabilityMeasure μ] in
private theorem sq_norm (x : Lp ℂ 2 μ) : ‖x‖^2 = ∫ ω, ‖x ω‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,←integral_complex_ofReal]
  change (RCLike.ofReal ‖x‖ : ℂ)^2 = _
  rw [←inner_self_eq_norm_sq_to_K,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

theorem AM_bound (a i : Mode) : ‖h.AM a i‖^2 ≤ o.diagCost μ (a.p+a.p) i.p := by
  refine le_trans (le_of_eq ?_) (h.diagonal_le _ i)
  rw [sq_norm,Observations.diagonal]
  apply integral_congr_ae
  filter_upwards [h.AM_ae a i,h.nonzero] with ω e nz
  rw [e,norm_mul,Observations.A,Mode.H_norm _ nz,mul_pow,Nat.mul_add,pow_add,sq]

omit [IsProbabilityMeasure μ] in
theorem AA_bound (a i : Mode) :
    ‖h.AA a i‖^2 = o.radialMoment μ ((a.p+i.p)+(a.p+i.p)) := by
  rw [sq_norm,Observations.radialMoment]
  apply integral_congr_ae
  filter_upwards [h.AA_ae a i,h.nonzero] with ω e nz
  rw [e,norm_mul,Observations.A,Mode.H_norm _ nz,Observations.A,Mode.H_norm _ nz,
    Nat.mul_add,pow_add,Nat.mul_add,pow_add,sq]

theorem inner_R (i j k l : Mode) (hij : 1 ≤ i.link j) (hkl : 1 ≤ k.link l) :
    ‖inner ℂ (h.R i j) (h.R k l)‖ ≤ ‖o.pair μ i.bar j.bar k l‖ := by
  have e : inner ℂ (h.R i j) (h.R k l) =
      ((i.link j : ℂ)⁻¹ * (k.link l : ℂ)⁻¹) * o.pair μ i.bar j.bar k l := by
    rw [Observations.pair,L2.inner_def,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.R_ae i j,h.R_ae k l,h.residual_bar i j] with ω u v r
    rw [u,v,r,RCLike.inner_apply,Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal]
    ring
  rw [e,norm_mul,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (hij.trans (le_abs_self _)))).trans
      (inv_le_one_of_one_le₀ (hkl.trans (le_abs_self _))))

theorem R_bound (i j : Mode) (hij : 1 ≤ i.link j) :
    ‖h.R i j‖^2 ≤ o.pairCost μ i.p j.p i.p j.p := by
  have b := h.inner_R i j i j hij hij
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at b
  exact b.trans (h.pair_bound ..)

theorem R_decay (i j : Mode) (hij : 1 ≤ i.link j) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (hkl : ∀ n, 1 ≤ (k n).link (l n))
    (gk : Tendsto (fun n => (k n).scale) atTop atTop)
    (gl : Tendsto (fun n => (l n).scale) atTop atTop) :
    Tendsto (fun n => inner ℂ (h.R i j) (h.R (k n) (l n))) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => h.inner_R i j (k n) (l n) hij (hkl n)) (h.pair_decay _ _ hk hl gk gl))

end DynkinMoments
#print axioms DynkinMoments.R_decay
end KiwiLean.S0005
