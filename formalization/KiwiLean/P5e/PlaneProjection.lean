import KiwiLean.P5e.WienerMesh
import KiwiLean.P5d.SegmentLaw

/-! Feed the planar estimates from the existing normalized segment laws.
Only the projected unit endpoint law is needed; the finer independent
Gaussian increment identities follow automatically. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d
noncomputable section

variable {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def shrink (N : ℕ) (x : Plane) := (Real.sqrt N)⁻¹ • x

theorem shrink_law (N : ℕ) : (planar 1).map (shrink N) = planar (N:ℝ)⁻¹ := by
  let c := (Real.sqrt N)⁻¹
  have he : (normal 1).map (c * ·) = normal (N:ℝ)⁻¹ := by
    rw [normal,normal,gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    simp [c,inv_pow,Real.sq_sqrt]
  change ((normal 1).prod (normal 1)).map (Prod.map (c * ·) (c * ·)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),he]
  rfl

variable (A : VectorD d →L[ℝ] Plane)

def project (f : WalkPath d) (t : ℝ) :=
  A (f (Set.projIcc (0:ℝ) 1 zero_le_one t))

def endpoint (f : WalkPath d) := A (f 1)

theorem endpoint_meas : Measurable (endpoint A) :=
  (A.continuous.comp (continuous_eval_const _)).measurable

theorem point_eq (f : WalkPath d) (t : ↥unitInterval) : project A f (t:ℝ) = A (f t) := by
  unfold project
  rw [Set.projIcc_val]

theorem projected_delta (hn : 0 < N) (i : Fin N) :
    delta i.val ∘ sample N ∘ project A = (shrink N ∘ endpoint A) ∘ segment hn i := by
  funext f
  have he (j : ℕ) (hj : j ≤ N) : sample N (project A f) j = A (f (boundary N j)) := by
    have hu : (boundary N j:ℝ) = (j:ℝ)/N := by simp [boundary,min_eq_left hj]
    change project A f ((j:ℝ)/N) = _
    rw [← hu,point_eq]
  change sample N (project A f) (i.val+1) - sample N (project A f) i.val =
    (Real.sqrt N)⁻¹ • A (Real.sqrt N •
      (f (blockTime hn i 1)-f (blockTime hn i 0)))
  rw [he _ (Nat.succ_le_of_lt i.isLt),he _ i.isLt.le,blockTime_one,blockTime_zero,
    map_smul,inv_smul_smul₀ (by positivity),map_sub]

theorem projected_law (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1) :
    PlanarLaw (project A) (B : Measure (WalkPath d)) := by
  have hm (n : ℕ) : Measurable (shrink n) := by unfold shrink; fun_prop
  refine ⟨fun f ↦ A.continuous.comp (f.continuous.comp continuous_projIcc),
    fun _ ↦ (A.continuous.comp (continuous_eval_const _)).measurable,?_,?_,?_⟩
  · filter_upwards [H.start] with f hf
    change project A f ((0:↥unitInterval):ℝ) = 0
    rw [point_eq,hf,map_zero]
  · intro n hn i hi
    rw [projected_delta A hn ⟨i,hi⟩,← Measure.map_map
      ((hm n).comp (endpoint_meas A)) (segment_measurable hn _),H.segment_map hn,
      ← Measure.map_map (hm n) (endpoint_meas A),h,shrink_law]
  · intro n hn
    have hi : iIndepFun (fun i ↦ segment (d := d) hn i) (B : Measure (WalkPath d)) := by
      refine (iIndepFun_iff_map_fun_eq_pi_map
        (fun i ↦ (segment_measurable hn i).aemeasurable)).mpr ?_
      rw [(H.segment_law hn).map_eq,Measure.map_id]
      simp_rw [H.segment_map hn]
    simp_rw [projected_delta A hn]
    exact hi.comp (fun _ ↦ shrink n ∘ endpoint A) (fun _ ↦ (hm n).comp (endpoint_meas A))

#print axioms projected_law
end
end KiwiLean.P5e.Pieces