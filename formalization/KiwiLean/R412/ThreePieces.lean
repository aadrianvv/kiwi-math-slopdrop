import KiwiLean.R412.Submetric
import KiwiLean.R412.OwnerBundle

/-!
# R412: the subintervals of the tripled graph

Each short edge survives intact. A long edge is divided at the
two ordered interior cuts, and every piece retains its own
orientation. The closed tiles cover the whole old edge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

variable {I U N : Type*}

namespace Diagram

abbrev Cells (S : Finset E) := ↥S ⊕ Tripling.Seam (Long S)

structure Incisions (w : E → ℝ) (S : Finset E) where
  positive : ∀ e, 0 < w e
  fst : Long S → ℝ
  snd : Long S → ℝ
  left : ∀ l, 0 < fst l
  ord : ∀ l, fst l < snd l
  right : ∀ l, snd l < w l.val

namespace Incisions

variable {S : Finset E} {w : E → ℝ} (C : Incisions w S)

def low : Cells S → ℝ
  | .inl _ => 0
  | .inr (_,0) => 0
  | .inr (l,1) => C.fst l
  | .inr (l,2) => C.snd l

def high : Cells S → ℝ
  | .inl e => w e.val
  | .inr (l,0) => C.fst l
  | .inr (l,1) => C.snd l
  | .inr (l,2) => w l.val

def base : Cells S → E
  | .inl e => e.val
  | .inr (l,_) => l.val

def split (H : Diagram V E) (S : Finset E) :
    Diagram (Tripling.Cluster V (Long S)) (Cells S) where
  src := Sum.elim (fun e => .inl (H.src e.val))
    (fun s => Tripling.side (⟨fun l => H.src l.val,fun l => H.dst l.val⟩ : Links V (Long S)) s false)
  dst := Sum.elim (fun e => .inl (H.dst e.val))
    (fun s => Tripling.side (⟨fun l => H.src l.val,fun l => H.dst l.val⟩ : Links V (Long S)) s true)

theorem ranges (i : Cells S) :
    0 ≤ C.low i ∧ C.low i < C.high i ∧ C.high i ≤ w (base i) := by
  rcases i with i|⟨l,k⟩
  · exact ⟨le_rfl,C.positive _,le_rfl⟩
  fin_cases k
  · exact ⟨le_rfl,C.left _,((C.ord l).trans (C.right l)).le⟩
  · exact ⟨(C.left _).le,C.ord _,(C.right _).le⟩
  exact ⟨((C.left l).trans (C.ord l)).le,C.right l,le_rfl⟩

theorem cover (e : E) (s : ℝ) (hs : s ∈ Set.Icc 0 (w e)) :
    ∃ i : Cells S, base i = e ∧ s - C.low i ∈ Set.Icc 0 (C.high i - C.low i) := by
  by_cases he : e ∈ S
  · exact ⟨.inl ⟨e,he⟩,rfl,by simpa only [low,high,sub_zero] using hs⟩
  let l : Long S := ⟨e,he⟩
  rcases le_total s (C.fst l) with hl | hl
  · exact ⟨.inr (l,0),rfl,by simp only [low,high,sub_zero]; exact ⟨hs.1,hl⟩⟩
  rcases le_total s (C.snd l) with hr | hr
  · exact ⟨.inr (l,1),rfl,sub_nonneg.mpr hl,sub_le_sub_right hr _⟩
  exact ⟨.inr (l,2),rfl,sub_nonneg.mpr hr,sub_le_sub_right hs.2 _⟩

def arcs : Subarcs w (Cells S) where
  edge := base
  offset := C.low
  length i := C.high i - C.low i
  positive i := sub_pos.mpr (C.ranges i).2.1
  low i := (C.ranges i).1
  high i := by
    rw [add_comm,sub_add_cancel]
    exact (C.ranges i).2.2
  cover := C.cover

omit [MetricSpace Y] in
theorem crosses (P : E → ℝ → Y) (e : E) :
    C.arcs.Crosses P e 0 (w e) := by
  by_cases he : e ∈ S
  · have hh := C.arcs.crosses P (.inl ⟨e,he⟩)
    simpa only [arcs,base,low,high,add_comm (0:ℝ),sub_add_cancel] using hh
  let l : Long S := ⟨e,he⟩
  have hh (k : Fin 3) : C.arcs.Crosses P e (C.low (.inr (l,k))) (C.high (.inr (l,k))) := by
    have hu := C.arcs.crosses P (.inr (l,k))
    have ht (i : Cells S) : C.arcs.offset i + C.arcs.length i = C.high i := by
      change C.low i + (C.high i - C.low i) = _
      rw [add_comm,sub_add_cancel]
    rw [ht] at hu
    exact hu
  have h₁ : C.arcs.Crosses P e 0 (C.fst l) := hh 0
  have h₂ : C.arcs.Crosses P e (C.fst l) (C.snd l) := hh 1
  have h₃ : C.arcs.Crosses P e (C.snd l) (w e) := hh 2
  exact (h₁.join h₂ (C.left l).le (C.ord l).le).join h₃
    ((C.left l).trans (C.ord l)).le (C.right l).le

end Incisions
end Diagram
end KiwiLean.R412.Routing
