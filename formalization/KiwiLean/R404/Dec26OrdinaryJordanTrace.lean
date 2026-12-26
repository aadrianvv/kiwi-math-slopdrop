import KiwiLean.R404.Dec26CCKRoomBuffer

/-! A selected Jordan circuit gives a physical domain by enclosure.  Only
closeness of its trace to the target is needed. No individual Voronoi
edge must be identified with any chosen contour parametrization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

theorem dual_near_selected_trace {R : ℝ} (rp : 0 < R) (U : Set Plane) (op : IsOpen U)
    {z : Plane} (hz : z ∈ domainDual (scaled R ⁻¹' U) R) :
    ∃ w ∈ frontier U, dist z w ≤ (5 / 3 : ℝ) / R := by
  obtain ⟨i,j,hi,hj,step,zi,_⟩ := hz
  exact exposed_hex_near_frontier rp op step hi hj zi

theorem dual_near_limit_trace (R : ℕ → ℝ) (rp : ∀ n, 0 < R n) (large : Tendsto R atTop atTop)
    (U : ℕ → Set Plane) (op : ∀ n, IsOpen (U n)) (target : Set Plane)
    (trace : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ frontier (U n),
      ∃ v ∈ target, dist w v < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ domainDual (scaled (R n) ⁻¹' (U n)) (R n),
      ∃ v ∈ target, dist z v < ε := by
  intro ε hp
  have inv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp large
  have small : ∀ᶠ n in atTop, (5/3:ℝ)/(R n) < ε/2 := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (inv.const_mul (5/3:ℝ)).eventually_lt_const (show (5/3:ℝ)*0 < ε/2 by rw [mul_zero]; positivity)
  filter_upwards [small, trace (ε/2) (by positivity)] with n r near z hz
  obtain ⟨w, hw, zw⟩ := dual_near_selected_trace (rp n) (U n) (op n) hz
  obtain ⟨v, hv, wv⟩ := near w hw
  exact ⟨v, hv, by linarith only [dist_triangle z w v,zw,wv,r]⟩

/-- This covers an oriented or unoriented uniform curve approximation:
the chosen correspondence can even depend on the mesh and tolerance and
need not be assumed continuous for this directed implication. -/
theorem directed_of_parameter_correspondence {A B : Type*}
    (γ : ℕ → A → Plane) (g : B → Plane) (U : ℕ → Set Plane) (target : Set Plane)
    (edges : ∀ n, frontier (U n) ⊆ range (γ n)) (wall : range g ⊆ target)
    (approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ f : A → B, ∀ a, dist (γ n a) (g (f a)) < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ frontier (U n), ∃ v ∈ target, dist w v < ε := by
  intro ε hp
  filter_upwards [approx ε hp] with n match' w hw
  obtain ⟨a,rfl⟩ := edges n hw
  obtain ⟨f,hn⟩ := match'
  exact ⟨g (f a),wall (mem_range_self _),hn a⟩

#print axioms dual_near_selected_trace
#print axioms dual_near_limit_trace
#print axioms directed_of_parameter_correspondence
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
