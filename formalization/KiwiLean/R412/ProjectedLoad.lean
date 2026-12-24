import KiwiLean.R412.SignedClock
import KiwiLean.R412.OscillationIntegral

/-!
# R412: the signed oscillation budget from graph interpolation

Use one projection of a lift of each label, extending the stored
positions only on its own support. It suffices to check single
graph-edge interpolations. The preimage of a strict signed crossing
then contains one and the same base point on the edge for every
label, regardless of the choice of lift.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412

variable {X I Y : Type*}

def Threshold.Family.onSupport (A : Threshold.Family I X) (S : Finset X) :
    Threshold.Family I X where
  labels := A.labels
  mass := A.mass
  points i := A.points i ∩ S
  nonnegative := A.nonnegative

namespace Adaptive.Interpolation
open Threshold

variable [MetricSpace Y] {G : SimpleGraph X} {F : Interpolation G Y}
  {A : Family I X} {S : Finset X} {t : X → ℝ} {point : ℝ → Y}
  {L s : ℝ}

def Projects (F : Interpolation G Y) (A : Family I X) (S : Finset X) (t : X → ℝ)
    (point : ℝ → Y) : Prop :=
  ∀ i ∈ A.labels, ∃ r : X → ℝ, (∀ x ∈ A.points i ∩ S, r x = t x) ∧
    ∀ x ∈ A.points i, ∀ y ∈ A.points i, G.Adj x y →
      ∀ q ∈ Set.Ioc (r x) (r y), point q ∈ F.arc x y

private theorem walk_crossing {x y : X} {r : X → ℝ} {q : ℝ} (p : G.Walk x y)
    (hp : ∀ a ∈ p.support, a ∈ S) (hx : r x < q) (hy : q ≤ r y) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ q ∈ Set.Ioc (r a) (r b) := by
  induction p with
  | nil => exact (hx.not_ge hy).elim
  | @cons a b z hab p ih =>
    rw [Walk.support_cons] at hp
    have hu := fun (u : X) (h : u ∈ p.support) => hp u (List.mem_cons_of_mem _ h)
    rcases lt_or_ge (r b) q with h|h
    · exact ih hu h hy
    exact ⟨a,hp _ (List.mem_cons_self ..),b,hu _ p.start_mem_support,hab,hx,h⟩

theorem Projects.hit (H : F.Projects A S t point) (hs : 0 < s) {a q : ℝ}
    {i : I} (hi : i ∈ A.labels) (hc : Joined G (A.points i))
    (h : crosses ((A.onSupport S).points i) (fun x => signed s a (t x)) q) :
    point (a+s*q) ∈ F.occupied (A.points i) := by
  obtain ⟨r,he,hr⟩ := H i hi
  obtain ⟨x,hx,y,hy,hl,hu⟩ := h
  obtain ⟨hl,hu⟩ := signed_cross hs hl hu
  rw [← he x hx] at hl
  rw [← he y hy] at hu
  obtain ⟨p,hp⟩ := hc x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  obtain ⟨u,hu,v,hv,hadj,hv'⟩ := walk_crossing p hp hl hu.le
  exact F.arc_sub hu hv (hr u hu v hv hadj _ hv')

theorem Projects.oscillations (H : F.Projects A S t point) (hs : 0 < s)
    (hw : F.window A L) (hc : ∀ i ∈ A.labels, Joined G (A.points i)) (z : X) (a : ℝ) :
    ∑ i ∈ A.labels, A.mass i * oscillation ((A.onSupport S).points i)
      (fun x => signed s a (t x)) ≤ 2*L := by
  apply oscillation_integral (A.onSupport S) _ z (fun _ => signed_range ..)
  intro q
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (F.point_load hw (point (a+s*q)))
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hl,H.hit hs hl (hc i hl) hu⟩
  · exact fun i hi _ => A.nonnegative i (mem_filter.mp hi).1

end Adaptive.Interpolation
end KiwiLean.R412
