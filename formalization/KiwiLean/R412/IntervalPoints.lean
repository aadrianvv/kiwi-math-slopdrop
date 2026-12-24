import KiwiLean.R412.GluedHost

/-!
# R412: the concrete metric graph of a finite diagram

Take the disjoint sum of vertices and all open edge interiors.
Every closed interval is mapped to that sum, retaining the
coordinate and name away from vertices. Nontrivial connected
diagrams have no isolated vertices, hence the intervals cover.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

variable (H : Diagram V E) (w : E → ℝ)

def Whole [Fintype E] := ∀ u v, H.Linked univ u v

theorem Whole.incident [Fintype E] [Nonempty E] {H : Diagram V E} (h : H.Whole) (u : V) :
    ∃ e, H.src e = u ∨ H.dst e = u := by
  by_contra! hn
  obtain ⟨e⟩ := ‹Nonempty E›
  have hp : H.Stable univ (fun v => v ≠ u) :=
    fun f _ => ⟨fun _ => (hn f).2,fun _ => (hn f).1⟩
  exact (h (H.src e) u _ hp).mp (hn e).1 rfl

abbrev IntervalPoints (V : Type*) (w : E → ℝ) :=
  V ⊕ Σ e, Set.Ioo 0 (w e)

def loc (e : E) (s : ℝ) : IntervalPoints V w :=
  if h : s ∈ Set.Ioo 0 (w e) then .inr ⟨e,⟨s,h⟩⟩ else
    .inl (if s = 0 then H.src e else H.dst e)

theorem loc_start (e : E) : H.loc w e 0 = .inl (H.src e) := by
  simp [loc]

theorem loc_end (e : E) (he : 0 < w e) : H.loc w e (w e) = .inl (H.dst e) := by
  simp [loc,he.ne']

theorem loc_middle (e : E) {s : ℝ} (hs : s ∈ Set.Ioo 0 (w e)) :
    H.loc w e s = .inr ⟨e,⟨s,hs⟩⟩ := by
  simp [loc,hs]

theorem loc_split (e : E) {s : ℝ} (hs : s ∈ Set.Icc 0 (w e)) :
    (∃ h : s ∈ Set.Ioo 0 (w e), H.loc w e s = .inr ⟨e,⟨s,h⟩⟩) ∨
    ∃ u, H.Tip w e s u ∧ H.loc w e s = .inl u := by
  rcases hs.1.eq_or_lt with h|h
  · subst s
    exact .inr ⟨_,.inl ⟨rfl,rfl⟩,H.loc_start w e⟩
  rcases hs.2.eq_or_lt with rfl|h'
  · exact .inr ⟨_,.inr ⟨rfl,rfl⟩,H.loc_end w e h⟩
  exact .inl ⟨⟨h,h'⟩,H.loc_middle w e ⟨h,h'⟩⟩

theorem loc_align : H.Aligned w (H.loc w) := by
  intro e s hs f t ht he
  rcases H.loc_split w e hs with ⟨a,h₁⟩|⟨a,ha,h₁⟩ <;>
    rcases H.loc_split w f ht with ⟨b,h₂⟩|⟨b,hb,h₂⟩ <;>
      rw [h₁,h₂] at he
  · have hh := congrArg (fun z : Σ e, Set.Ioo 0 (w e) => (z.1,z.2.val)) (Sum.inr.inj he)
    exact .inl (Prod.mk.inj hh)
  · cases he
  · cases he
  have hu := Sum.inl.inj he
  subst b
  exact .inr ⟨_,ha,hb⟩

theorem glued [Fintype E] [Nonempty E] (hc : H.Whole) (hw : ∀ e, 0 < w e) :
    H.Glued w (H.loc w) Sum.inl := by
  refine ⟨hw,H.loc_start w,fun e => H.loc_end w e (hw e),?_,
    H.loc_align w,fun u v => ⟨_,hc u v⟩⟩
  rintro (u|⟨e,⟨s,hs⟩⟩)
  · obtain ⟨e,he|he⟩ := hc.incident u
    · exact ⟨e,0,⟨le_rfl,(hw _).le⟩,by rw [H.loc_start,he]⟩
    exact ⟨e,w e,⟨(hw _).le,le_rfl⟩,by rw [H.loc_end w e (hw e),he]⟩
  exact ⟨e,s,⟨hs.1.le,hs.2.le⟩,(H.loc_middle w e hs).symm⟩

end Diagram
end KiwiLean.R412.Routing
