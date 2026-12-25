import KiwiLean.R404.RingBufferedImages
/-! # Buffered room comparison survives arbitrary vanishing digitization
One threshold works for every room and port in the fixed inner chart,
even when those sets depend on the mesh. The finite approximations
may include every tile that touches the set, not just its centers. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology

theorem buffered_noisy_room {f g : ℂ → ℂ} {A B U : Set ℂ} {e C δ : ℝ}
    (ep : 0<e) (cp : 0<C) (diff : DifferentiableOn ℂ g U)
    (within : B ⊆ U) (buffer : ∀ x∈A, closedBall x e ⊆ B)
    (low : ∀ x∈A, ∀ z∈closedBall x e, dist z x ≤ C * dist (g z) (g x))
    (near : ∀ x∈A, dist (f x) (g x) < e/C/2-δ) {S : Set ℂ}
    (digit : ∀ z ∈ S, ∃ x ∈ A, dist z (f x) ≤ δ) : S ⊆ g '' B := by
  intro z hz
  obtain ⟨x,hx,close⟩ := digit z hz
  have cmp := dist_triangle z (f x) (g x)
  have pay := near x hx
  have small : dist z (g x) < e/C/2 := by linarith only [cmp,close,pay]
  exact image_mono (buffer x hx) (inverse_buffer ep cp diff ((buffer x hx).trans within)
    (low x hx) (mem_ball.mpr small))

theorem simultaneous_digitized_rooms {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {K U : Set ℂ}
    {e C : ℝ} (ep : 0<e) (cp : 0<C) (within : K ⊆ U)
    (diff : ∀ i, DifferentiableOn ℂ (F i) U) (holo : DifferentiableOn ℂ H U)
    (fl : ∀ i, ∀ x∈K, ∀ y∈K, dist x y ≤ C * dist (F i x) (F i y))
    (hl : ∀ x∈K, ∀ y∈K, dist x y ≤ C * dist (H x) (H y))
    (lim : TendstoUniformlyOn F H atTop K) (Δ : ℕ → ℝ) (vanish : Tendsto Δ atTop (𝓝 0))
    (digit : ℕ → Set ℂ → Set ℂ) (close : ∀ i S z, z∈digit i S → ∃ w∈S, dist z w ≤ Δ i) :
    ∀ᶠ i in atTop, ∀ A B : Set ℂ, B ⊆ K → (∀ x∈A, closedBall x e ⊆ B) →
      digit i (H '' A) ⊆ F i '' B ∧ digit i (F i '' A) ⊆ H '' B := by
  have eps : 0<e/C/4 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim _ eps,vanish.eventually_lt_const eps] with i fit m
  intro A B bin room
  have ain : A ⊆ K := fun x hx => bin (room x hx (mem_closedBall_self ep.le))
  have noisy (f : ℂ → ℂ) (z : ℂ) (hz : z ∈ digit i (f '' A)) :
      ∃ x∈A,dist z (f x) ≤ Δ i := by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := close i (f '' A) z hz
    exact ⟨x,hx,h⟩
  constructor
  · apply buffered_noisy_room ep cp (diff i) (bin.trans within) room
      (fun x hx z hz => fl i z (bin (room x hx hz)) x (ain hx)) _ (noisy H)
    intro x hx; linarith only [fit x (ain hx),m]
  · apply buffered_noisy_room ep cp holo (bin.trans within) room
      (fun x hx z hz => hl z (bin (room x hx hz)) x (ain hx)) _ (noisy (F i))
    intro x hx; rw [dist_comm]; linarith only [fit x (ain hx),m]

#print axioms simultaneous_digitized_rooms
end KiwiLean.R404.RingTransfer
