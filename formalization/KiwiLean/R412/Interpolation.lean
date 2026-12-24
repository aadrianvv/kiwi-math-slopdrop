import KiwiLean.R412.ArcCover
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# R412: the connected interpolated image of a label

An edge of the augmented source has a prescribed curve of speed
at most one. Nonedges may use the constant curve at their first
vertex. Each occupied set is compact and preconnected as soon as
the label vertices can be joined in the induced graph. Every point
of it is within one of the image of a label vertex.
-/

set_option autoImplicit false
open MeasureTheory Measure Metric Set SimpleGraph
open scoped ENNReal
noncomputable section

namespace KiwiLean.R412.Adaptive

structure Interpolation {X : Type*} (G : SimpleGraph X) (Y : Type*) [MetricSpace Y] where
  send : X → Y
  curve : X → X → ℝ → Y
  speed : ∀ a b, LipschitzWith 1 (curve a b)
  start : ∀ a b, curve a b 0 = send a
  finish : ∀ a b, G.Adj a b → curve a b 1 = send b
  covers : ∀ y, ∃ a b, ∃ t ∈ Icc (0:ℝ) 1, y = curve a b t

namespace Interpolation

variable {X Y : Type*} {G : SimpleGraph X} [MetricSpace Y] (F : Interpolation G Y)
  {S : Finset X} {a b : X} {y : Y}

def arc (a b : X) := F.curve a b '' Icc 0 1

def occupied (S : Finset X) : Set Y := ⋃ a ∈ (S : Set X), ⋃ b ∈ (S : Set X), F.arc a b

theorem mem_occupied : y ∈ F.occupied S ↔ ∃ a ∈ S, ∃ b ∈ S, y ∈ F.arc a b := by
  simp only [occupied,mem_iUnion,Finset.mem_coe,exists_prop]

theorem arc_sub (ha : a ∈ S) (hb : b ∈ S) : F.arc a b ⊆ F.occupied S :=
  fun _ hy => F.mem_occupied.mpr ⟨_,ha,_,hb,hy⟩

theorem arc_start (a b : X) : F.send a ∈ F.arc a b :=
  ⟨0,left_mem_Icc.mpr zero_le_one,F.start _ _⟩

theorem arc_end (h : G.Adj a b) : F.send b ∈ F.arc a b :=
  ⟨1,right_mem_Icc.mpr zero_le_one,F.finish _ _ h⟩

theorem send_mem (ha : a ∈ S) : F.send a ∈ F.occupied S :=
  F.arc_sub ha ha (F.arc_start _ _)

theorem near (hy : y ∈ F.occupied S) :
    ∃ a ∈ S, dist (F.send a) y ≤ 1 := by
  obtain ⟨u,hu,v,_,t,ht,rfl⟩ := F.mem_occupied.mp hy
  refine ⟨u,hu,?_⟩
  rw [← F.start u v]
  apply (lipschitzWith_iff_dist_le_mul.mp (F.speed u v) 0 t).trans
  rw [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1]
  exact ht.2

theorem edge (h : G.Adj a b) : dist (F.send a) (F.send b) ≤ 1 := by
  rw [← F.start a b,← F.finish a b h]
  simpa using lipschitzWith_iff_dist_le_mul.mp (F.speed a b) 0 1

theorem compact (S : Finset X) : IsCompact (F.occupied S) :=
  S.finite_toSet.isCompact_biUnion fun a _ =>
    S.finite_toSet.isCompact_biUnion fun b _ => isCompact_Icc.image (F.speed a b).continuous

theorem arc_connected (a b : X) : IsPreconnected (F.arc a b) :=
  isPreconnected_Icc.image _ (F.speed a b).continuous.continuousOn

theorem walk_connected (p : G.Walk a b) (hp : ∀ u ∈ p.support, u ∈ S) :
    ∃ T ⊆ F.occupied S, F.send a ∈ T ∧ F.send b ∈ T ∧ IsPreconnected T := by
  induction p with
  | @nil u =>
    exact ⟨_,F.arc_sub (hp u (by simp)) (hp u (by simp)),F.arc_start _ _,
      F.arc_start _ _,F.arc_connected _ _⟩
  | @cons a v b h p ih =>
    rw [Walk.support_cons] at hp
    obtain ⟨T,ht,hu,hv,hc⟩ := ih (fun u he => hp u (List.mem_cons_of_mem _ he))
    exact ⟨F.arc a v ∪ T,union_subset
      (F.arc_sub (hp _ (List.mem_cons_self ..))
        (hp _ (List.mem_cons_of_mem _ p.start_mem_support))) ht,
      .inl (F.arc_start _ _),.inr hv,
      IsPreconnected.union (F.send v) (F.arc_end h) hu (F.arc_connected _ _) hc⟩

def Joined (G : SimpleGraph X) (S : Finset X) :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ p : G.Walk a b, ∀ u ∈ p.support, u ∈ S

theorem connected (hs : Joined G S) : IsPreconnected (F.occupied S) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨u,hu,v,hv,hx⟩ := F.mem_occupied.mp hx
  obtain ⟨s,hs',t,ht,hy⟩ := F.mem_occupied.mp hy
  obtain ⟨p,hp⟩ := hs u hu s hs'
  obtain ⟨T,hT,ha,hb,hc⟩ := F.walk_connected p hp
  refine ⟨(F.arc u v ∪ T) ∪ F.arc s t,
    union_subset (union_subset (F.arc_sub hu hv) hT) (F.arc_sub hs' ht),
    .inl (.inl hx),.inr hy,?_⟩
  exact IsPreconnected.union (F.send s) (.inr hb) (F.arc_start _ _)
    (IsPreconnected.union (F.send u) (F.arc_start _ _) ha (F.arc_connected _ _) hc)
    (F.arc_connected _ _)

def all : ArcCover (Set.univ : Set Y) (X × X) 1 where
  arc i := F.curve i.1 i.2
  lip i := F.speed _ _
  cover y _ := by
    obtain ⟨a,b,t,ht,h⟩ := F.covers y
    exact ⟨(a,b),t,ht,h⟩

include F in
theorem total_length [Fintype X] [MeasurableSpace Y] [BorelSpace Y] :
    hausdorffMeasure 1 (Set.univ : Set Y) ≤ ENNReal.ofReal ((Fintype.card X:ℝ)^2) := by
  simpa [pow_two] using F.all.length

end Interpolation

end KiwiLean.R412.Adaptive
