import KiwiLean.R404.DriveCellClassify
import KiwiLean.R404.DriveCellLayout

/-! A score uses finitely many fixed decisions about boundary contacts.
Different summands can use different addresses and different compatible
families of contacts at the same address. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic


variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {a d : ℤ}

namespace Contact

local notation "μ₀" => fun k n => product (odd (k*n))

instance productProb (k : ℕ) : IsProbabilityMeasure (product k) := by
  unfold product
  infer_instance


structure Test (k : ℕ) where
  size : ℕ
  layout : Layout (Fin size) k
  accept : Set (Fin size → Bool)

namespace Test
variable (T : Test k)

def event (n : ℕ) : Set Records := Decision.bits T.layout.read n ⁻¹' T.accept

theorem measured (n : ℕ) : MeasurableSet (T.event n) := by
  have m : Measurable (Decision.bits T.layout.read n) := by
    refine Measurable.of_eval fun i => ?_
    have eq : (fun G => Decision.bits T.layout.read n G i) =
        (T.layout.read n i).piecewise (fun _ => true) (fun _ => false) := by
      funext G
      by_cases h : G ∈ T.layout.read n i <;> simp [Decision.bits,h]
    rw [eq]
    exact Measurable.piecewise (T.layout.measured _ _) measurable_const measurable_const
  exact (T.accept.toFinite.measurableSet).preimage m

theorem limit :
    ∃ p, Tendsto (fun n => (product (odd (k*n))).real (T.event n)) atTop (𝓝 p) :=
  T.layout.priced.classify T.layout.measured _

end Test

structure Score (k : ℕ) where
  count : ℕ
  item : Fin count → Test k
  weight : Fin count → ℝ

namespace Score
variable (S : Score k)

def value (n : ℕ) (G : Records) :=
  ∑ i, ((S.item i).event n).indicator (fun _ => S.weight i) G

theorem integrable (n : ℕ) : Integrable (S.value n) (product (odd (k*n))) :=
  integrable_finsetSum _ fun i _ =>
    (integrable_const _).indicator ((S.item i).measured n)

theorem limit :
    ∃ p, Tendsto (fun n => ∫ G, S.value n G ∂product (odd (k*n))) atTop (𝓝 p) := by
  choose p hp using fun i => (S.item i).limit
  refine ⟨_,(tendsto_finsetSum Finset.univ (fun i _ => (hp i).mul_const (S.weight i))).congr ?_⟩
  intro n
  unfold value
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator ((S.item i).measured n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator ((S.item i).measured _),setIntegral_const,smul_eq_mul]

#print axioms limit

end Score

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
