import KiwiLean.R404.DriveExchange

/-! Fubini for the local reading at one address. Uniform control of
the scalar price off an exceptional set of external conditions
controls the full sample, without a common coupling inside the cell. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Exchange
open ProbabilityTheory KiwiLean.R404.GPSRoom
variable {A B : Set Sheets} {a : Sheets}

def slice (c : Site) (A : Set Sheets) (a : Sheets) := plug c a ⁻¹' A

theorem slice_meas (m : MeasurableSet A) (c : Site) (a : Sheets) :
    MeasurableSet (slice c A a) :=
  ((preserving c).measurable.comp (measurable_const.prodMk measurable_id)) m

theorem formula (m : MeasurableSet A) (c : Site) :
    Integrable (fun a => Exact.mass (slice c A a)) independent ∧
    independent.real A = ∫ a, Exact.mass (slice c A a) ∂independent := by
  let G := (fun p : Sheets × Config => plug c p.1 p.2) ⁻¹' A
  let f := G.indicator (fun _ => (1:ℝ))
  have g : MeasurableSet G := (preserving c).measurable m
  have i : Integrable f (independent.prod crit) := (integrable_const _).indicator g
  have eq : (fun a => Exact.mass (slice c A a)) =
      (fun a => ∫ ω, f (a,ω) ∂crit) := by
    funext a
    have e : (fun ω => f (a,ω)) = (slice c A a).indicator (fun _ => (1:ℝ)) := rfl
    rw [e,integral_indicator (slice_meas m _ _),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [eq]
  refine ⟨i.integral_prod_left,?_⟩
  rw [← integral_prod f i]
  unfold f
  rw [integral_indicator g,setIntegral_const,smul_eq_mul,mul_one]
  exact ((preserving c).measureReal_preimage m.nullMeasurableSet).symm

theorem compare (m : MeasurableSet A) (r : MeasurableSet B) (c : Site)
    {Z : Set Sheets} (z : MeasurableSet Z) {δ : ℝ} (p : 0 ≤ δ)
    (cost : ∀ a ∉ Z, |Exact.mass (slice c A a) - Exact.mass (slice c B a)| ≤ δ) :
    |independent.real A-independent.real B| ≤ δ + independent.real Z := by
  obtain ⟨i,e⟩ := formula m c
  obtain ⟨j,f⟩ := formula r c
  let g := Z.indicator (fun _ => (1:ℝ))
  have h : Integrable g independent := (integrable_const _).indicator z
  rw [e,f,← integral_sub i j,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have eq : δ + independent.real Z = ∫ a, δ + g a ∂independent := by
    rw [integral_add (integrable_const _) h,integral_const,probReal_univ,one_smul]
    unfold g
    rw [integral_indicator z,setIntegral_const,smul_eq_mul,mul_one]
  rw [eq]
  apply integral_mono (i.sub j).norm ((integrable_const _).add h)
  intro a
  change ‖Exact.mass (slice c A a) - Exact.mass (slice c B a)‖ ≤ δ + g a
  rw [Real.norm_eq_abs]
  unfold g
  by_cases u : a ∈ Z
  · rw [indicator_of_mem u,abs_le]
    have bound (T : Set Config) : 0 ≤ Exact.mass T ∧ Exact.mass T ≤ 1 :=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    constructor <;> linarith [bound (slice c A a),bound (slice c B a)]
  rw [indicator_of_notMem u,add_zero]
  exact cost a u

#print axioms compare

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
