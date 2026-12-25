import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic
/-! # Buffered room inclusions for moving conformal maps

Hausdorff convergence alone need not preserve contacts with an open
room. A uniform lower metric estimate on a holomorphic map supplies
an honest interior ball. A single uniform convergence threshold
then works for every buffered pair of rooms at a given clearance. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology

theorem inverse_buffer {f : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {e C : ℝ} (ep : 0<e) (cp : 0<C)
    (diff : DifferentiableOn ℂ f U) (within : closedBall x e ⊆ U)
    (low : ∀ z ∈ closedBall x e, dist z x ≤ C * dist (f z) (f x)) :
    ball (f x) (e/C/2) ⊆ f '' closedBall x e := by
  have hc : DiffContOnCl ℂ f (ball x e) := ⟨diff.mono (ball_subset_closedBall.trans within),
    (diff.continuousOn.mono (by rwa [closure_ball x ep.ne']))⟩
  apply hc.ball_subset_image_closedBall ep
  · intro z hz
    rw [← dist_eq_norm,div_le_iff₀ cp,mul_comm]
    have b := low z (sphere_subset_closedBall hz)
    rwa [mem_sphere.mp hz] at b
  · have punct : ∀ᶠ z : ℂ in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
    have near : ∀ᶠ z : ℂ in 𝓝[≠] x, z ∈ ball x e :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ep)
    have nz : ∀ᶠ z : ℂ in 𝓝[≠] x, f z ≠ f x := by
      filter_upwards [punct,near] with z zx znear
      intro eq
      apply zx
      apply dist_le_zero.mp
      simpa only [eq,dist_self,mul_zero] using low z (ball_subset_closedBall znear)
    exact nz.frequently.filter_mono nhdsWithin_le_nhds

theorem buffered_room_image {f g : ℂ → ℂ} {A B U : Set ℂ} {e C : ℝ}
    (ep : 0<e) (cp : 0<C) (diff : DifferentiableOn ℂ g U)
    (within : B ⊆ U) (buffer : ∀ x∈A, closedBall x e ⊆ B)
    (low : ∀ x∈A, ∀ z∈closedBall x e, dist z x ≤ C * dist (g z) (g x))
    (near : ∀ x∈A, dist (f x) (g x) < e/C/2) : f '' A ⊆ g '' B := by
  rintro _ ⟨x,hx,rfl⟩
  exact image_mono (buffer x hx) (inverse_buffer ep cp diff ((buffer x hx).trans within)
    (low x hx) (mem_ball.mpr (near x hx)))

theorem simultaneous_buffered_images {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {K U : Set ℂ}
    {e C : ℝ} (ep : 0<e) (cp : 0<C) (within : K ⊆ U)
    (diff : ∀ i, DifferentiableOn ℂ (F i) U) (holo : DifferentiableOn ℂ H U)
    (fl : ∀ i, ∀ x∈K, ∀ y∈K, dist x y ≤ C * dist (F i x) (F i y))
    (hl : ∀ x∈K, ∀ y∈K, dist x y ≤ C * dist (H x) (H y))
    (lim : TendstoUniformlyOn F H atTop K) :
    ∀ᶠ i in atTop, ∀ A B : Set ℂ, B ⊆ K → (∀ x∈A, closedBall x e ⊆ B) →
      H '' A ⊆ F i '' B ∧ F i '' A ⊆ H '' B := by
  have pay := Metric.tendstoUniformlyOn_iff.mp lim (e/C/2) (by positivity)
  filter_upwards [pay] with i fit
  intro A B bin room
  have ain : A ⊆ K := fun x hx => bin (room x hx (mem_closedBall_self ep.le))
  constructor
  · exact buffered_room_image ep cp (diff i) (bin.trans within) room
      (fun x hx z hz => fl i z (bin (room x hx hz)) x (ain hx)) (fun x hx => fit x (ain hx))
  · exact buffered_room_image ep cp holo (bin.trans within) room
      (fun x hx z hz => hl z (bin (room x hx hz)) x (ain hx))
      (fun x hx => by rw [dist_comm]; exact fit x (ain hx))

#print axioms inverse_buffer
#print axioms simultaneous_buffered_images
end KiwiLean.R404.RingTransfer
