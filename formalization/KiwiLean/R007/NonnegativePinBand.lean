import KiwiLean.R007.GaussianManyBands
import KiwiLean.R007.SoftPinEnvelope
import KiwiLean.R007.ShellSupport
/-! Uniform *relative* stability of arbitrary nonnegative finite soft walls
under negative endpoint pins. This works even when the shifted wall takes
negative values. The physical noise measure and its normalization are used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem nonnegative_pin_band {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0≤C ∧ ∀ {T e : ℝ}, 1≤T → e∈Icc 0 (1/2) →
    ∀ {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    let A := {w | ∀ i, J (interior T (t i)) w ≤ k i}
    P.real A-P.real {w | ∀ i,J (interior T (t i)) w ≤ k i-e*boxWall T (t i)} ≤ C*e*P.real A := by
  obtain ⟨p,hp,p1,H⟩ := shell_support law
  let c := -log p
  have hc : 0≤c := neg_nonneg.mpr (log_nonpos hp.le p1)
  have hq := sub_pos.mpr pin_decay_mem.2
  refine ⟨2*c/(1-pinDecay),by positivity,?_⟩
  intro T e hT he ι _ t k ht hk
  let j := fun i => ⌊endDepth T (t i)⌋₊
  let n := ⌊T⌋₊+1
  let w := fun m : ℕ => 2*e*pinDecay^m
  have wh (m : ℕ) : w m ∈ Icc 0 1 := by
    have q := pow_le_one₀ pin_decay_mem.1.le pin_decay_mem.2.le (n:=m)
    refine ⟨mul_nonneg (by linarith [he.1]) (pow_nonneg pin_decay_mem.1.le _),?_⟩
    exact (mul_le_mul_of_nonneg_left q (by linarith [he.1] : 0 ≤ 2*e)).trans (by linarith [he.2])
  have inside (i : ι) : j i<n := Nat.lt_succ_of_le (Nat.floor_mono (endDepth_mem (ht i)).2)
  have G := finite_block_lower_band (eval_process law (interior T)) (fun _ => eval_meas J _)
    (fun _ => eval_mean law _) (finite_covariance_nonnegative law T) t k j w n
    (fun i _ => hk i) (fun m _ => wh m) hp p1
    (fun m _ => H hT (fun i : {i // j i=m} => t i) m (fun i => ht i) (fun i => i.property))
  let A := {x | ∀ i, J (interior T (t i)) x ≤ k i}
  let B := {x | ∀ i, J (interior T (t i)) x ≤ k i+if j i<n then -w (j i) else 0}
  let K := {x | ∀ i, J (interior T (t i)) x ≤ k i-e*boxWall T (t i)}
  have sub : B ⊆ K := by
    intro x h i
    have f := h i
    rw [ite_eq_left (inside i)] at f
    have m := mul_le_mul_of_nonneg_left (pin_shell_envelope (ht i)) he.1
    dsimp [w,j] at f
    linarith only [f,m]
  refine (sub_le_sub_left (measureReal_mono (μ:=P) sub) (P.real A)).trans (G.trans ?_)
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_left (pin_envelope_sum n he.1) hc).trans_eq (by dsimp [c];ring)
#print axioms nonnegative_pin_band
end KiwiLean.R007.Gaussian
