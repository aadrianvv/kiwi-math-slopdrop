import KiwiLean.P5e.TubeArrival
import KiwiLean.P5e.RestartEpoch
import KiwiLean.P5e.AnchorPrefix
import KiwiLean.P5e.AnchorBall

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory Restart Bonus
open scoped NNReal ENNReal
noncomputable section

def validInsertion (k : ℕ) (H M : ℝ) : Set Path :=
  {x | epoch entrance (32*k) x ≠ ∞} ∩ Insertion entrance k H M

theorem validInsertion_decided (k : ℕ) (H M : ℝ) :
    Decided (epoch entrance (32*k)) (validInsertion k H M) :=
  epoch_decided entrance_stop (32*k) (inserted_meas H M)
    (fun _ hx => insertion_iff_part H M (epoch_toNNReal hx))

def insertEvent (A : Set Path) (τ : Path → ℝ≥0∞) (k : ℕ) (H M : ℝ) :=
  A ∩ fresh τ ⁻¹' validInsertion k H M

def insertStop (τ : Path → ℝ≥0∞) (k : ℕ) :=
  after τ (epoch entrance (32*k))

theorem insert_decided {A : Set Path} {τ : Path → ℝ≥0∞}
    (ht : Stop τ) (ha : Decided τ A) (k : ℕ) (H M : ℝ) :
    Decided (insertStop τ k) (insertEvent A τ k H M) :=
  ha.after ht (validInsertion_decided k H M)

theorem insert_probability {A : Set Path} {τ : Path → ℝ≥0∞}
    (ht : Stop τ) (ha : Decided τ A)
    (hf : ∀ᵐ x ∂Law (wiener unitCov), entrance x ≠ ∞) (k : ℕ) (H M : ℝ) :
    (Law (wiener unitCov)).real (insertEvent A τ k H M) =
      (Law (wiener unitCov)).real A *
        (Law (wiener unitCov)).real (Insertion entrance k H M) := by
  let B := wiener unitCov
  have he := restart (wiener_spec unitCov) ht ha (validInsertion_decided k H M).1
  change Law B (insertEvent A τ k H M) = Law B A * Law B (validInsertion k H M) at he
  rw [measureReal_def,he,ENNReal.toReal_mul]
  have hu := epoch_measure (wiener_spec unitCov) entrance_stop hf (32*k)
    (Insertion entrance k H M)
  change Law B (validInsertion k H M) = _ at hu
  rw [hu]
  rfl

theorem insert_clock {A : Set Path} {τ : Path → ℝ≥0∞}
    (ha : Decided τ A) {k : ℕ} {H M : ℝ} {x : Path}
    (hx : x ∈ insertEvent A τ k H M) :
    (insertStop τ k x).toNNReal = (τ x).toNNReal +
      clock entrance (shift x (τ x).toNNReal) (32*k) := by
  have h₁ := (ha.2 x hx.1).1
  have h₂ : epoch entrance (32*k) (fresh τ x) ≠ ∞ := hx.2.1
  rw [insertStop,after,ENNReal.toNNReal_add h₁ h₂,epoch_toNNReal h₂]
  rfl

#print axioms insert_probability
#print axioms insert_clock
end
end KiwiLean.P5e.Tube
