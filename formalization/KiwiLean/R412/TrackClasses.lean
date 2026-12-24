import KiwiLean.R412.RulerSites

/-!
# R412: the four actual anchor classes per edge

Group sites by their edge, the incident tag, and a single extra
bit for the exceptional two-endpoint track. At most two tags
occur on the support. The resulting classes satisfy both anchor
packing hypotheses and have total cardinality at most four times
the number of edges. Only local preservation of the ruler on
same-tag subarcs up to six anchor radii is required.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}

def Tracks.Short (P : R.Tracks) :=
  ∀ e x y, x ∈ (P.walk e).support → y ∈ (P.walk e).support →
    R.atlas.tag x = R.atlas.tag y → R.graph.dist x y ≤ 6*R.radius →
      |(R.ruler e).ρ x-(R.ruler e).ρ y| ≤ gd R.graph x y

namespace Tracks.Anchors

variable {P : R.Tracks} (W : P.Anchors) (H : R.LocalTests)

def group (R : Scheme X J I B L E) (i : R.Slots) : E × Bool × Bool :=
  (i.1,decide (R.atlas.tag (R.atSlot i) = R.atlas.tag (R.ruler i.1).left),
    decide (R.steps i.1 ≤ 1 ∧ i.2.val = 0))

def pos (R : Scheme X J I B L E) (i : R.Slots) :=
  (R.ruler i.1).ρ (R.atSlot i)

omit [Fintype L] [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem separated {i j : R.Slots} (hg : group R i = group R j) (hn : i ≠ j) :
    32*(R.D:ℝ) ≤ |pos R i-pos R j| := by
  obtain ⟨e,i⟩ := i
  obtain ⟨f,j⟩ := j
  have hh : e = f := congrArg Prod.fst hg
  subst f
  have hi : i ≠ j := fun h => hn (h ▸ rfl)
  have he : 1 < R.steps e := by
    have hh : decide (R.steps e ≤ 1 ∧ i.val = 0) = decide (R.steps e ≤ 1 ∧ j.val = 0) :=
      congrArg (fun u => u.2.2) hg
    by_contra! h
    have h₀ : i.val ≠ j.val := fun h => hi (Fin.ext h)
    rcases eq_or_ne i.val 0 with he|he
    · have h' : j.val ≠ 0 := by omega
      simp [h,he,h'] at hh
    have h' : j.val = 0 := by omega
    simp [h,he,h'] at hh
  exact (R.ruler e).site_separated he hi

include W H

theorem same_tag {e : E} (i j : Fin (R.steps e+1))
    (hg : group R ⟨e,i⟩ = group R ⟨e,j⟩) :
    R.atlas.tag ((R.ruler e).site i) = R.atlas.tag ((R.ruler e).site j) := by
  let x := (R.ruler e).site i
  let y := (R.ruler e).site j
  have he : decide (R.atlas.tag x = R.atlas.tag (R.ruler e).left) =
      decide (R.atlas.tag y = R.atlas.tag (R.ruler e).left) := congrArg (fun u => u.2.1) hg
  have hx := P.supported _ _ (W.belongs e i)
  have hy := P.supported _ _ (W.belongs e j)
  rcases H.situated e with ⟨l,_,hl,_,h⟩|⟨c,_,h⟩
  · have hh : R.atlas.tag (R.ruler e).left = R.atlas.graph.src l :=
      (congrArg R.atlas.tag hl).trans (R.atlas.gate_tag l)
    rw [hh] at he
    rcases (h x hx) with hx|hx <;> rcases (h y hy) with hy|hy
    · exact hx.trans hy.symm
    · have hu : R.atlas.tag y = R.atlas.graph.src l := by exact (of_decide_eq_true (he.symm.trans (decide_eq_true hx)))
      exact hx.trans hu.symm
    · have hu : R.atlas.tag x = R.atlas.graph.src l := by exact (of_decide_eq_true (he.trans (decide_eq_true hy)))
      exact hu.trans hy.symm
    exact hx.trans hy.symm
  exact (h x hx).trans (h y hy).symm

theorem nearby (hs : P.Short) {i j : R.Slots} (hg : group R i = group R j)
    (hd : R.graph.dist (R.atSlot i) (R.atSlot j) ≤ 6*R.radius) :
    |pos R i-pos R j| ≤ gd R.graph (R.atSlot i) (R.atSlot j) := by
  obtain ⟨e,i⟩ := i
  obtain ⟨f,j⟩ := j
  have hh : e = f := congrArg Prod.fst hg
  subst f
  exact hs e _ _ (W.belongs e i) (W.belongs e j) (W.same_tag H i j hg) hd

def classes (hs : P.Short) :
    AnchorClasses R.graph R.anchor R.radius R.D (E × Bool × Bool) where
  group i := group R (W.index i)
  pos i := pos R (W.index i)
  sep i j h hn := separated h (fun he => hn (W.index.injective he))
  short i j hg hd := by
    rw [W.placed,W.placed] at hd ⊢
    exact W.nearby H hs hg hd

omit W in
theorem count : Fintype.card (E × Bool × Bool) ≤ 4*R.b := by
  have h : Fintype.card E ≤ R.b := by exact_mod_cast H.edge_count
  simp only [Fintype.card_prod,Fintype.card_bool]
  omega

end Tracks.Anchors
end KiwiLean.R412.Routing.Scheme
