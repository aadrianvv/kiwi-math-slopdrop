import KiwiLean.S0003.Guard
import KiwiLean.S0003.SliceCount

/-! Earliest representatives on an arbitrary finite sample.
The lower bound allows any prescribed test offsets, even those
that reach beyond the window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α ι : Type*} [DecidableEq α] {d : ℕ}

omit [DecidableEq α] in
lemma flag_unique {s : Finset α} (P : α → Prop)
    (u : ∀ i ∈ s, ∀ j ∈ s, P i → P j → i = j) :
    flag (∃ i ∈ s, P i) = ∑ i ∈ s, flag (P i) := by
  by_cases e : ∃ i ∈ s, P i
  · rw [flag_true e]
    obtain ⟨i,hi,g⟩ := e
    rw [Finset.sum_eq_single_of_mem i hi,flag_true g]
    exact fun j hj ne => flag_false (fun p => ne (u j hj i hi p g))
  rw [flag_false e]
  exact (Finset.sum_eq_zero fun i hi => flag_false (fun p => e ⟨i,hi,p⟩)).symm

def selected (C : Set (Coord d)) (x : Coord d) (Y : Finset (Coord d)) :=
  x ∈ C ∧ ∀ y ∈ Y, x+y ∉ C

variable (F : α → Form d) (a : α → ℝ) (s : Finset α)

lemma guard_flag (x : Coord d) (Y : Finset (Coord d)) :
    flag (Guard F a s x ∅ Y) =
      ∑ t ∈ s.powerset, flag (selected (chamber F a s t) x Y) := by
  rw [guard_anchor]
  exact flag_unique (fun t => selected (chamber F a s t) x Y)
    (fun _ hi _ hj g k => unique_sign F a hi hj g.1 k.1)

variable [LinearOrder ι] (u : Finset ι) (z : ι → Coord d)

def before (i : ι) := (u.filter (· < i)).image (fun j => z j - z i)

lemma before_iff (C : Set (Coord d)) (i : ι) :
    selected C (z i) (before u z i) ↔ z i ∈ C ∧ ∀ j ∈ u, j < i → z j ∉ C := by
  unfold selected before
  rw [Finset.forall_mem_image]
  simp

lemma first_iff (C : Set (Coord d)) :
    ((z '' (↑u : Set ι)) ∩ C).Nonempty ↔ ∃ i ∈ u, selected C (z i) (before u z i) := by
  classical
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,h⟩
    let r := u.filter (fun i => z i ∈ C)
    have e : r.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
    obtain ⟨b,k⟩ := Finset.mem_filter.mp (r.min'_mem e)
    refine ⟨_,b,(before_iff u z C _).mpr ⟨k,?_⟩⟩
    intro i hi l p
    exact l.not_ge (r.min'_le i (Finset.mem_filter.mpr ⟨hi,p⟩))
  rintro ⟨i,hi,h⟩
  exact ⟨_,⟨i,hi,rfl⟩,h.1⟩

lemma sample_flag (C : Set (Coord d)) :
    flag ((z '' (↑u : Set ι)) ∩ C).Nonempty =
      ∑ i ∈ u, flag (selected C (z i) (before u z i)) := by
  rw [first_iff]
  apply flag_unique
  intro i hi j hj p q
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (((before_iff u z C j).mp q).2 i hi l p.1)
  · exact l
  exact False.elim (((before_iff u z C i).mp p).2 j hj l q.1)

theorem sample_representatives :
    count F a (z '' (↑u : Set ι)) s =
      ∑ i ∈ u, flag (Guard F a s (z i) ∅ (before u z i)) := by
  unfold count
  simp_rw [sample_flag,guard_flag]
  rw [Finset.sum_comm]

variable {κ : Type*} [Fintype κ] {Q : Set (Coord d)}
    {B : κ → Set (Coord d)} {Z : Finset (Coord d)}

lemma flag_bound {α : Type*} {s : Finset α} (P : α → Prop)
    {i : α} (hi : i ∈ s) (h : P i) : 1 ≤ ∑ j ∈ s, flag (P j) :=
  (flag_true h).ge.trans (Finset.single_le_sum (f := fun j => flag (P j))
    (fun _ _ => flag_nonneg _) hi)

lemma sample_le (c : ∀ i ∈ u, z i ∈ Q)
    (r : ∀ i ∈ u, ∀ y ∈ Z, z i + y ∈ Q → y ∈ before u z i)
    (w : ∀ C : Set (Coord d), Convex ℝ C → ∀ x ∈ C, x ∈ Q → ∀ y ∈ C, y ∉ Q →
      ∃ j, (B j ∩ C).Nonempty) {C : Set (Coord d)} (v : Convex ℝ C) :
    flag ((z '' (↑u : Set ι)) ∩ C).Nonempty ≤
      (∑ j, flag (B j ∩ C).Nonempty) + ∑ i ∈ u, flag (selected C (z i) Z) := by
  have P := Finset.sum_nonneg (s := Finset.univ) (fun j _ => flag_nonneg (B j ∩ C).Nonempty)
  have H := Finset.sum_nonneg (s := u) (fun i _ => flag_nonneg (selected C (z i) Z))
  by_cases h : ((z '' (↑u : Set ι)) ∩ C).Nonempty
  · rw [flag_true h]
    obtain ⟨i,hi,k⟩ := (first_iff u z C).mp h
    by_cases e : selected C (z i) Z
    · exact (flag_bound (fun j => selected C (z j) Z) hi e).trans (le_add_of_nonneg_left P)
    have D : ∃ y ∈ Z, z i + y ∈ C := by
      by_contra! p
      exact e ⟨k.1,p⟩
    obtain ⟨y,hy,l⟩ := D
    obtain ⟨j,hj⟩ := w C v (z i) k.1 (c i hi) _ l (fun p => k.2 y (r i hi y hy p) l)
    exact (flag_bound (fun i => (B i ∩ C).Nonempty) (Finset.mem_univ j) hj).trans
      (le_add_of_nonneg_right H)
  rw [flag_false h]
  exact add_nonneg P H

theorem sample_boundary (c : ∀ i ∈ u, z i ∈ Q)
    (r : ∀ i ∈ u, ∀ y ∈ Z, z i + y ∈ Q → y ∈ before u z i)
    (w : ∀ C : Set (Coord d), Convex ℝ C → ∀ x ∈ C, x ∈ Q → ∀ y ∈ C, y ∉ Q →
      ∃ j, (B j ∩ C).Nonempty) :
    count F a (z '' (↑u : Set ι)) s ≤
      (∑ j, count F a (B j) s) + ∑ i ∈ u, flag (Guard F a s (z i) ∅ Z) := by
  unfold count
  simp_rw [guard_flag]
  rw [Finset.sum_comm (s := Finset.univ),Finset.sum_comm (s := u),←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => sample_le u z c r w (chamber_convex _ _ _ _)

end Arrangement
end KiwiLean.S0003
