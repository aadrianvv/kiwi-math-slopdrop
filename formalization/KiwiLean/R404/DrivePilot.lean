import KiwiLean.R404.DriveDraw

/-! Reference solutions driven by clipped grid reconstructions.
The clipping scale for the angular equation depends only on the
chosen grid and tolerance, uniformly over all real grid data. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem alarmDiscount_mem (a f : ℝ → ℝ) (T r : ℝ) :
    alarmDiscount a f T r ∈ Icc (0:ℝ) 1 := by
  let S := insert 0 ((fun t => exp (-t)) '' arrivals a f T r)
  have zero : (0:ℝ) ∈ S := mem_insert _ _
  have bound : (1:ℝ) ∈ upperBounds S := by
    intro x hx
    rcases hx with rfl|⟨t,mem,rfl⟩
    · exact zero_le_one
    exact exp_le_one_iff.mpr (neg_nonpos.mpr mem.1.1)
  exact ⟨le_csSup ⟨_,bound⟩ zero,csSup_le ⟨_,zero⟩ bound⟩

namespace Polygon

theorem pilot (m : ℕ) {δ T r : ℝ} (dp : 0 < δ) (tp : 0 ≤ T) (rp : 0 < r) :
    ∃ (d : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ → ℝ), 0 < d ∧ d ≤ r/10 ∧
      ∀ y : EuclideanSpace ℝ (Fin m), Reference d T (path (r/40) δ y) (f y) ∧
        ∀ t ∈ Icc 0 T, -(r/10) ≤ path (r/40) δ y t + f y t := by
  let L : ℝ := m*(r/40)/δ
  let d := min (r/10) (min (1/4) (1/(1+L)))
  have lp : 0 ≤ L := by unfold L;positivity
  have pos : 0 < d := by unfold d;positivity
  have small : d ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have bd : L*d ≤ 1 := by
    have le : d ≤ 1/(1+L) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 1+L)).mp le,pos]
  let a := fun y : EuclideanSpace ℝ (Fin m) => path (r/40) δ y
  have ca (y) : ContinuousOn (a y) (Icc 0 T) := (path_cont _ _ _).continuousOn
  choose f ref using fun y => reference_exists pos (by linarith [Real.two_le_pi]) tp (ca y)
  refine ⟨d,f,pos,min_le_left _ _,fun y => ⟨ref y,?_⟩⟩
  intro t ht
  apply (ref y).lower pos small (by positivity) (ca y) (zero _ dp _) _ ht
  intro x z _ xz _
  have u := path_lip (by positivity : 0 ≤ r/40) dp (m:=m) y x z
  rw [abs_of_nonpos (sub_nonpos.mpr xz),neg_sub] at u
  apply (le_abs_self _).trans
  apply u.trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ pos]
  change L*(z-x)*d ≤ z-x
  linarith only [mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr xz)]

theorem bad_measurable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)
    (fin : U.Finite) (T : ℕ) (h δ : ℝ) : MeasurableSet (bad P T h δ) := by
  let f := fun ω => decide (ω ∈ bad P T h δ)
  have me : Measurable f := finite_local_measurable fin fun ω ν he => by
    have same (t : ℝ) : driver P ω t = driver P ν t :=
      congrArg Prod.fst (read_stats P t (fun _ _ => 1) U.ncard P.first ω ν (by rwa [P.sites]))
    apply decide_eq_decide.mpr
    simp only [bad,mem_ofPred_eq,same]
  rw [show bad P T h δ = f ⁻¹' {true} by ext;simp [f]]
  exact (measurableSet_singleton true).preimage me

end Polygon
#print axioms Polygon.pilot

end
end KiwiLean.R404.Triangular.Drive
