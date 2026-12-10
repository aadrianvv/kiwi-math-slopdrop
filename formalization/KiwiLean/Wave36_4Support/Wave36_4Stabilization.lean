module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave36_4

/-- A convergent trajectory eventually contained in a finite set must
stabilize, not just converge. -/
theorem finite_range_eventually_constant {A : Type*} [TopologicalSpace A] [T1Space A]
    {u : ℕ → A} {a : A} (h : Tendsto u atTop (𝓝 a))
    (s : Finset A) (hs : ∀ᶠ n in atTop, u n ∈ s) :
    ∀ᶠ n in atTop, u n = a := by
  classical
  have H : ∀ᶠ n in atTop, ∀ b ∈ s.erase a, u n ≠ b := by
    rw [Finset.eventually_all]
    intro b hb
    exact h.eventually (eventually_ne_nhds (Finset.mem_erase.mp hb).1.symm)
  filter_upwards [hs,H] with n hn hN
  by_contra hb
  exact hN (u n) (Finset.mem_erase.mpr ⟨hb,hn⟩) rfl

/-- For locally finite point configurations with distinct horizontal
coordinates, convergence of the first horizontal location identifies
one actual point of the configuration. -/
theorem finite_box_first_point_stabilizes
    (p : ℕ → ℝ × ℝ) (box : Finset (ℝ × ℝ)) (x : ℝ)
    (hbox : ∀ᶠ n in atTop, p n ∈ box)
    (hinj : Set.InjOn Prod.fst (box : Set (ℝ × ℝ)))
    (hx : Tendsto (fun n => (p n).1) atTop (𝓝 x)) :
    ∃ b ∈ box, b.1 = x ∧ ∀ᶠ n in atTop, p n = b := by
  have hs : ∀ᶠ n in atTop, (p n).1 ∈ box.image Prod.fst := by
    filter_upwards [hbox] with n hn
    exact Finset.mem_image.mpr ⟨p n,hn,rfl⟩
  have hX := finite_range_eventually_constant hx (box.image Prod.fst) hs
  obtain ⟨k,hk,hkx⟩ := (hbox.and hX).exists
  refine ⟨p k,hk,hkx,?_⟩
  filter_upwards [hbox,hX] with n hn hnx
  exact hinj hn hk (hnx.trans hkx.symm)

#print axioms finite_box_first_point_stabilizes
end KiwiLean.Wave36_4
