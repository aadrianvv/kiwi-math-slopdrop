import KiwiLean.P5e.SpectralExtraction
import KiwiLean.P5e.SpectralMean
import KiwiLean.P5e.TubeDEuclidean
import Mathlib.Tactic.Module

/-! A spherical mean mode exists for every pointed closed solid convex
cone. The only path-support input below is a straight line in the open
exterior, used to ensure the seed is nonzero at one point. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {K : Set (Euclid d)} {v : Euclid d}

theorem seed_live (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0) :
    ∃ z ∈ ball (0:Euclid d) 1, 0 < seed K z := by
  have hp := norm_pos_iff.mpr hn
  let z := -((1/2 / ‖v‖ : ℝ) • v)
  have hz : ‖z‖ = 1/2 := by
    unfold z
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hu : -z ∈ K := by
    unfold z
    rw [neg_neg]
    exact hk.smul _ (by positivity) _ hv
  have hz' : z ∉ K := by
    intro h
    rw [hk.pointed z h hu,norm_zero] at hz
    norm_num at hz
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (hk.closed.isOpen_compl.mem_nhds (show z ∈ Kᶜ from hz'))
  let a := fun t : ↥unitInterval ↦ (6*(t:ℝ)) • z
  let ε := min 1 r
  have he' : 0 < ε := by unfold ε; positivity
  obtain ⟨c,hc,hm⟩ := TubeD.euclidean_support d (by norm_num : (0:ℝ) ≤ 3) he'
  have ha (t u : ↥unitInterval) : ‖a t-a u‖ ≤ 3*dist t u := by
    unfold a
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),
      hz,Subtype.dist_eq,Real.dist_eq]
    exact le_of_eq (by ring)
  have hh := hc.trans_le (hm a (by simp [a]) ha)
  have hw : (brown d).map (normWindow 1) = (standard d : Measure (Piece d)) :=
    unit_map (wiener_spec (1 : Matrix (Fin d) (Fin d) ℝ))
  rw [← hw,map_measureReal_apply (normWindow_meas (d := d) 1) (TubeD.course_meas a ε)] at hh
  refine ⟨z,by rw [mem_ball,dist_zero_right,hz]; norm_num,hh.trans_le ?_⟩
  unfold seed
  refine measureReal_mono ?_ (measure_ne_top (brown d) _)
  intro x hx
  have hb (t : ℝ≥0) (ht : t ≤ 1) :
      ‖toEuclidean d (x t) - (6*(t:ℝ)) • z‖ ≤ ε := by
    let u : ↥unitInterval := ⟨t,t.property,ht⟩
    have hh' := (show normWindow 1 x ∈ TubeD.course a ε from hx) u
    rw [normWindow_apply,NNReal.coe_one,Real.sqrt_one,inv_one,one_smul,one_mul] at hh'
    exact hh'
  refine ⟨1,?_,fun t ht h ↦ ?_⟩
  · have hb' := hb 1 le_rfl
    rw [NNReal.coe_one,mul_one] at hb'
    have h₀ : ‖(7:ℝ) • z‖ = 7/2 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num),hz]; ring
    have h₁ : (7:ℝ) • z = place z x 1 - (toEuclidean d (x 1) - (6:ℝ) • z) := by
      unfold place
      module
    rw [h₁] at h₀
    linarith only [norm_sub_le (place z x 1) (toEuclidean d (x 1) - (6:ℝ) • z),h₀,hb',
      show ε ≤ 1 from min_le_left _ _]
  have hi := hk.add_mem h (hk.smul (6*(t:ℝ)) (by positivity) _ hu)
  refine (show place z x t + (6*(t:ℝ)) • (-z) ∉ K from he ?_) hi
  rw [mem_closedBall,dist_eq_norm,smul_neg,place,show
    z + toEuclidean d (x t) + -((6*(t:ℝ)) • z) - z =
      toEuclidean d (x t) - (6*(t:ℝ)) • z by abel]
  exact (hb t ht).trans (min_le_right _ _)

variable [Nonempty (Fin d)]

theorem seed_profile (hk : IsClosed K) : Profile K (seed K) :=
  ⟨seed_meas hk,fun z ↦ (seed_range K z).1,fun _ hz ↦ seed_zero hz,
    ⟨1,fun z ↦ (seed_range K z).2⟩,fun _ _ hr ha ↦ seed_submean hk hr ha,
    fun _ _ hr ha he ↦ seed_mean hk hr ha he⟩

theorem ballMode (hk : Pointed K) (hv : v ∈ interior K) (hn : v ≠ 0) :
    ∃ r H, BallMode K r H := by
  obtain ⟨x,hx,hp⟩ := seed_live hk (interior_subset hv) hn
  exact extract hk (seed_profile hk.closed) hv hn hx hp

#print axioms ballMode
end
end KiwiLean.P5e.Cone.Caps
