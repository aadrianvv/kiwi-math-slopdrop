import KiwiLean.Wave5_6PoleSupport.ClusterRadius
import KiwiLean.Wave5_6PoleSupport.RotatedPole

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
namespace KiwiLean.Wave5_6

theorem norm_of_root_neg_one {ζ : ℂ} {d : ℕ} (hd : 0<d) (hζ : ζ^d = -1) :
    ‖ζ‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hd.ne').mp
  rw [← norm_pow,hζ,norm_neg,norm_one]

theorem rotated_actual_reciprocal_trace {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (ζ : ℂ) (hζ : ζ^d = -1) (R : ℝ≥0)
    (hR : (ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).radius = R)
    (t : ℝ) (ht0 : 0 < t) (ht : t < R) :
    let A := (avoidanceEGF (σ:=σ))⁻¹
    let lin := -(ζ*(PowerSeries.coeff 1 A:ℝ))
    let off : ℂ := -((PowerSeries.coeff 0 A:ℝ):ℂ)
    (complexSeries A).sum (ζ*(t:ℂ))+(lin*(t:ℂ)+off) =
      ζ^m * (((ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).sum t:ℝ):ℂ) := by
  let A := (avoidanceEGF (σ:=σ))⁻¹
  let p := ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))
  let q := complexSeries A
  let b₀ : ℂ := (PowerSeries.coeff 0 A:ℝ)
  let b₁ : ℂ := ζ*(PowerSeries.coeff 1 A:ℝ)
  have HpR : p.radius = R := hR
  have HqR : q.radius = R := (realClusterRadius_eq_reciprocal σ d hd rule).symm.trans hR
  have Ht : (‖t‖₊:ℝ≥0∞)<(R:ℝ≥0∞) := by
    exact_mod_cast (show ‖t‖<R by simpa [Real.norm_of_nonneg ht0.le] using ht)
  have hp : t ∈ Metric.eball (0:ℝ) p.radius := by
    rw [mem_eball_zero_iff,HpR]
    exact Ht
  have Hζnorm : ‖ζ‖=1 := norm_of_root_neg_one hd hζ
  have hq : ζ*(t:ℂ) ∈ Metric.eball (0:ℂ) q.radius := by
    rw [mem_eball_zero_iff,HqR]
    exact_mod_cast (show ‖ζ*(t:ℂ)‖<R by rwa [norm_mul,Hζnorm,one_mul,Complex.norm_real,Real.norm_of_nonneg ht0.le])
  have HP := (p.hasSum hp).map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have HP' : HasSum (fun n => ((positiveClusterCoeff σ n:ℝ):ℂ)*(t:ℂ)^n)
      ((p.sum t:ℝ):ℂ) := by
    simpa only [p,ofScalars_apply_eq,smul_eq_mul,Function.comp_def,Complex.ofRealCLM_apply,
      Complex.ofReal_mul,Complex.ofReal_pow] using HP
  have HQ := q.hasSum hq
  have Hzero : HasSum (fun n : ℕ => if n=0 then b₀ else 0) b₀ := hasSum_ite_eq 0 b₀
  have Hone : HasSum (fun n : ℕ => if n=1 then b₁*(t:ℂ) else 0) (b₁*(t:ℂ)) :=
    hasSum_ite_eq 1 (b₁*(t:ℂ))
  have HH := (Hzero.add Hone).add (HP'.mul_left (ζ^m))
  have EQ (n : ℕ) : q n (fun _ => ζ*(t:ℂ)) =
      ((if n=0 then b₀ else 0)+(if n=1 then b₁*(t:ℂ) else 0)) +
      ζ^m*(((positiveClusterCoeff σ n:ℝ):ℂ)*(t:ℂ)^n) := by
    simp only [q,complexSeries,ofScalars_apply_eq,smul_eq_mul]
    by_cases h0 : n=0
    · subst n
      simp [positiveClusterCoeff,b₀]
    · by_cases h1 : n=1
      · subst n
        simp [positiveClusterCoeff,b₁]
        ring
      · rw [ite_eq_right h0,ite_eq_right h1,zero_add,zero_add,mul_pow]
        rw [← mul_assoc,mul_comm ((PowerSeries.coeff n A:ℝ):ℂ),rotated_cluster_coefficient σ d hd rule ζ hζ n (by omega)]
        ring
  have HH' : HasSum (fun n => q n (fun _ => ζ*(t:ℂ)))
      ((b₀+b₁*(t:ℂ))+ζ^m*((p.sum t:ℝ):ℂ)) := by
    convert HH using 2 with n
    exact EQ n
  have H := HQ.unique HH' 
  change q.sum (ζ*(t:ℂ))+(-b₁*(t:ℂ)+(-b₀)) = ζ^m*((p.sum t:ℝ):ℂ)
  rw [H]
  ring

#print axioms rotated_actual_reciprocal_trace
end KiwiLean.Wave5_6
