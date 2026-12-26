import KiwiLean.R404.QuadPhysical
import KiwiLean.R404.QuadKernel

/-! The angular placement follows from convergence of the
rescaled physical marks in domains comparable by homotheties
with uniform approach cones. Only a lower bound on the four
angular gaps, rather than their individual limits, is used. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open KiwiLean.R404.GPSRoom.Signals

def Landmark (V : ℕ → Set Site) (L : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ (B : ℝ) (a : ℂ), 0 < B ∧
    (∀ᶠ n in atTop, Cone (V n) 0 (z n) (L n) B) ∧
    Tendsto (fun n => z n / (L n:ℂ)) atTop (𝓝 a)

variable {V : ℕ → Set Site} {z : ℕ → ℂ} {L : ℕ → ℝ}

theorem Landmark.big (h : Landmark V L z) (D : ∀ n, DiskMap (V n))
    (large : Tendsto L atTop atTop) : Tendsto (fun n => radius (V n)) atTop atTop := by
  obtain ⟨_,_,_,good,_⟩ := h
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [good,large.eventually (eventually_ge_atTop (2*b))] with n ok high
  exact le_trans (by linarith : b ≤ L n/2) (ok.radius_bound (D n))

theorem Landmark.stable (h : Landmark V L z) (D : ∀ n, DiskMap (V n))
    (sub : Nested V L) : Stable V z := by
  obtain ⟨_,_,bp,cones,lim⟩ := h
  exact sub.stable D bp cones lim

theorem dilation_layout {s : ℕ → ℕ} {B : ℕ → Set Site} {marks : ℕ → Triple}
    (dom : ∀ n, Domain (V n)) (D : ∀ n, Pointed (V n))
    (large : Tendsto L atTop atTop) (sub : Nested V L)
    (base : Landmark V L (fun n => (D n).edge 0))
    (target : ∀ i, Landmark V L (fun n => (D n).edge (marks n i)))
    (apart : ∃ c : ℝ, 1/2 < c ∧ ∀ᶠ n in atTop, Gap (marks n) c)
    (shores : ∀ᶠ n in atTop, ∃ t, Aligned (s n) (B n) t ((D n).quad (dom n) (marks n))) :
    ∃ z, Layout s B z := by
  let E := fun n => (D n).toDiskMap
  exact Placement.layout ⟨V,dom,D,marks,base.big E large,apart,base.stable E sub,
    fun i => (target i).stable E sub,shores⟩

#print axioms dilation_layout

end
end KiwiLean.R404.Triangular.QuadLimit
