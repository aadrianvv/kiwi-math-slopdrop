import KiwiLean.R404.Dec25CorridorDiskSpokesCore
import KiwiLean.R404.PivotalRanks

/-! # Alternation at disk exits via a missing pairing

A two-step path along the small hexagon is enough to join
any two nonantipodal spokes with different colors. Its middle site
has one of the two colors, so belongs to one of the two components. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock GPSLocal Bridge
open Nolin.Gates
open scoped Classical
open PivotalAngle KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
variable {R : ℝ} {w : Config}

private theorem short_arc (i j : Fin 6) (ne : i ≠ j) (near : ¬opposite i j) :
    adjacent (neighbor i) (neighbor j) ∨ ∃ k : Fin 6,
      adjacent (neighbor i) (neighbor k) ∧ adjacent (neighbor j) (neighbor k) := by
  revert ne near
  fin_cases i <;> fin_cases j <;> unfold opposite adjacent <;> decide

private theorem color_split {i j : Fin 4} (diff : i.val % 2 ≠ j.val % 2) (c a : Bool) :
    a = parityColor c i ∨ a = parityColor c j := by
  unfold parityColor
  split_ifs <;> first | omega | cases a <;> cases c <;> decide

theorem polar (charts : DomainCharts) (rp : 1 < R) (A : Ends R w) :
    ∃ (τ : Equiv.Perm (Fin 4)) (b : Bool),
      (∀ i, A.col (τ i) = parityColor b i) ∧
      ¬joined (inside R) (A.last (τ 0)) (A.last (τ 2)) (A.last (τ 1)) (A.last (τ 3)) := by
  have pos : 0 < R := by linarith
  have expd i : Exposed (inside R) (A.last i) (A.exit i) :=
    ⟨(A.link i).target_mem.1,(A.far i).not_gt,A.edge i⟩
  have stop i : A.last i ∈ A.cluster i := A.link i
  have inj : Function.Injective A.last := by
    intro i j e
    exact A.unique rp (stop i) (e.symm ▸ stop j)
  obtain ⟨τ,miss⟩ := missing charts (domain pos) expd inj
  have root : (0 : Site) ∈ inside R := by simpa [inside,euclideanRadius_zero] using pos
  have sub i : A.cluster i ⊆ inside R \ {0} := by
    intro z h
    exact ⟨(Walk.target_mem h).1,(Walk.target_mem h).2.1⟩
  have off : Pairwise fun i j => Disjoint (A.cluster i) (A.cluster j) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ l r => ne (A.unique rp l r)
  have path i : Walk (A.cluster i) (neighbor (A.direction i)) (A.last i) :=
    ((A.link i).restrict_of_component (V:=A.cluster i) (fun _ h => h)).mono inter_subset_right
  have short (i j : Fin 4) (diff : i.val % 2 ≠ j.val % 2)
      (near : ¬opposite (A.direction i) (A.direction j)) :
      Walk (A.cluster i ∪ A.cluster j) (A.start i) (A.start j) := by
    have beginWalk : Walk (A.cluster i ∪ A.cluster j) (A.start i) (A.start i) :=
      Walk.refl (Or.inl (path i).1)
    have endWalk : A.start j ∈ A.cluster i ∪ A.cluster j := Or.inr (path j).1
    rcases short_arc _ _ (A.ordered.injective.ne (by rintro rfl;exact diff rfl)) near with h|⟨k,a,b⟩
    · exact beginWalk.tail h endWalk
    have mid : neighbor k ∈ A.cluster i ∪ A.cluster j := by
      have nz : neighbor k ≠ 0 := by fin_cases k <;> decide
      have small := (neighbor_near k).trans_lt rp
      rcases color_split diff A.first (w (neighbor k)) with eq|eq
      · exact Or.inl ((Walk.refl (A.link i).1).tail a ⟨small,nz,eq⟩)
      exact Or.inr ((Walk.refl (A.link j).1).tail b ⟨small,nz,eq⟩)
    exact (beginWalk.tail a mid).tail (adjacent_symm b) endWalk
  obtain ⟨b,hb⟩ := order_parity ranked τ (order root sub off path A.ordered short τ miss) A.first
  exact ⟨τ,b,hb,miss⟩

#print axioms polar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
