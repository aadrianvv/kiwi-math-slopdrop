import KiwiLean.P5d.MatchingCovariance

/-! A concrete reference law indexed by a matrix. The input sequence is
the countable product of multivariate Gaussians with that covariance.
Its Brownian limit is shared by every centered iid walk of the same
covariance. No path-law witness is a parameter. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology
noncomputable section

variable {d : ℕ}

abbrev GaussianStream (d : ℕ) := ℕ → EuclideanSpace ℝ (Fin d)

def streamLaw (S : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (GaussianStream d) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ multivariateGaussian 0 S),inferInstance⟩

def streamSteps (ω : GaussianStream d) (i : ℕ) : VectorD d := WithLp.ofLp (ω i)

theorem stream_eval (S : Matrix (Fin d) (Fin d) ℝ) (i : ℕ) :
    HasLaw (fun ω : GaussianStream d ↦ ω i) (multivariateGaussian 0 S)
      (streamLaw S : Measure (GaussianStream d)) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ multivariateGaussian 0 S) i).hasLaw

theorem stream_iid (S : Matrix (Fin d) (Fin d) ℝ) :
    WalkIID streamSteps (streamLaw S : Measure (GaussianStream d)) := by
  let L : EuclideanSpace ℝ (Fin d) → VectorD d := WithLp.ofLp
  have hm : Measurable L := by unfold L; fun_prop
  refine ⟨measurable_pi_iff.mpr (fun i ↦ hm.comp (measurable_pi_apply i)),?_,?_,?_,?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ multivariateGaussian 0 S)
      (X := fun _ ↦ L) (fun _ ↦ hm)
  · intro i
    exact ((stream_eval S 0).identDistrib (stream_eval S i)).comp hm
  · intro i
    let T := EuclideanSpace.proj i (𝕜 := ℝ)
    have ht := (stream_eval S 0).integral_comp T.continuous.measurable.aestronglyMeasurable
    rw [T.integral_comp_id_comm IsGaussian.integrable_id,integral_id_multivariateGaussian,
      map_zero] at ht
    exact ht
  · intro i
    let T := EuclideanSpace.proj i (𝕜 := ℝ)
    exact (stream_eval S 0).memLp_comp (IsGaussian.memLp_dual _ T 2 (by simp))

theorem stream_covariance {S : Matrix (Fin d) (Fin d) ℝ} (hs : S.PosSemidef) :
    stepCovariance streamSteps (streamLaw S : Measure (GaussianStream d)) = S := by
  ext i j
  have hi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by fun_prop
  have hj : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) := by fun_prop
  exact ((stream_eval S 0).covariance_fun_comp hi.aemeasurable hj.aemeasurable).trans
    (covariance_eval_multivariateGaussian hs i j)

def wiener (S : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (WalkPath d) :=
  (stream_iid S).brownian

theorem wiener_spec (S : Matrix (Fin d) (Fin d) ℝ) :
    BrownianMesh streamSteps (streamLaw S : Measure (GaussianStream d)) (wiener S) :=
  (stream_iid S).brownian_spec

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

theorem WalkIID.brownian_eq_wiener (h : WalkIID X (P : Measure Ω))
    (hs : S.PosSemidef) (he : stepCovariance X (P : Measure Ω) = S) :
    h.brownian = wiener S :=
  h.brownian_eq_of_covariance (stream_iid S) (he.trans (stream_covariance hs).symm)

theorem WalkIID.wiener_mesh (h : WalkIID X (P : Measure Ω))
    (hs : S.PosSemidef) (he : stepCovariance X (P : Measure Ω) = S) :
    BrownianMesh X (P : Measure Ω) (wiener S) :=
  h.brownian_eq_wiener hs he ▸ h.brownian_spec

theorem WalkIID.wiener_limit (h : WalkIID X (P : Measure Ω))
    (hs : S.PosSemidef) (he : stepCovariance X (P : Measure Ω) = S) :
    Tendsto (dyadicLaw P X) atTop (𝓝 (wiener S)) :=
  h.dyadic_invariance (h.wiener_mesh hs he)

#print axioms stream_iid
#print axioms stream_covariance
#print axioms WalkIID.wiener_limit
end
end KiwiLean.P5d
