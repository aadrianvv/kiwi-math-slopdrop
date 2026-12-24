import KiwiLean.R412.ExpandedSites

/-!
# R412: the large-gap profile jump

Take the first anchor beyond the right point. A preceding primary
close to that anchor cannot be far to the left of the other point,
by the ordered inequalities. Expanding this primary (or the right
endpoint) supplies a strictly intermediate profile site.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Threshold.Chain

variable {X I : Type*} {n : ℕ} {D ε s K : ℝ} (C : Chain X n D) {x y : X}

theorem bracketing_owner (he : 0 < ε) (hg : 1000*D ≤ C.ρ y - C.ρ x)
    (hd : ε ≤ pdist C.metric x y) :
    ∃ p ∈ C.owners ε, C.ρ x - 10*D ≤ C.r p ∧ C.r p ≤ C.ρ y + 84*D := by
  have hp := C.unit_pos
  rcases le_or_gt (C.ρ y + 20*D) (C.ρ C.raw.right) with hr|hr
  · obtain ⟨q,hq,hq'⟩ := C.cover (by linarith [(C.bounds y).1]) hr
    obtain ⟨p,hp',hle,hnear⟩ := (primaries_spec C.metric C.site he).2 q
    have hu := (C.span (L := 0) (fun i => (C.steps i).1) hle).1
    rw [zero_mul] at hu
    refine ⟨p,mem_insert_of_mem hp',?_,by linarith⟩
    by_contra! h
    have hl : C.r p + 10*D < C.ρ x := by linarith
    have hxy : C.ρ x + 10*D < C.ρ y := by linarith
    have hy : C.ρ y + 10*D < C.r q := by linarith
    have hx : C.ρ x + 10*D < C.r q := by linarith
    have ha := (max_le_iff.mp (C.ordered _ x _ hl hx)).2
    have hb := (max_le_iff.mp (C.ordered x y _ hxy hy)).1
    exact hnear.not_ge (hd.trans (hb.trans ha))
  · refine ⟨Fin.last n,mem_insert_self ..,?_⟩
    rw [r,C.last]
    constructor <;> linarith [(C.bounds y).2]

theorem intermediate_site (he : 0 < ε) (hg : 1000*D ≤ C.ρ y - C.ρ x)
    (hd : ε ≤ pdist C.metric x y) :
    ∃ i : C.selected ε, C.ρ x + 10*D < C.r i.val ∧ C.r i.val + 10*D < C.ρ y := by
  obtain ⟨p,hp,hl,hr⟩ := C.bracketing_owner he hg hd
  let z := max (C.ρ x + 100*D) (min (C.r p) (C.ρ y - 100*D))
  have hd' := C.unit_pos
  have hz : C.ρ x + 100*D ≤ z := le_max_left ..
  have hz' : z ≤ C.ρ y - 100*D := max_le (by linarith) (min_le_right ..)
  have hlo : C.r p - 184*D ≤ z :=
    (le_min (by linarith : C.r p - 184*D ≤ C.r p) (by linarith)).trans (le_max_right ..)
  have hhi : z ≤ C.r p + 110*D := max_le (by linarith)
    ((min_le_left _ _).trans (by linarith))
  obtain ⟨i,hi,hi'⟩ := C.cover (show 0 ≤ z by linarith [(C.bounds x).1])
    (by linarith [(C.bounds y).2])
  have hs : |C.r i - C.r p| ≤ 1600*D := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨⟨i,C.near_selected hp hs⟩,by change C.ρ x + 10*D < C.r i; linarith,
    by change C.r i + 10*D < C.ρ y; linarith⟩

def Payable (A : Family I X) (K : ℝ) :=
  ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (C.raw.value j) ≤ 2*K

def net (A : Family I X) (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) :=
  A.net (C.restricted ε) hs he K

variable {A : Family I X}

theorem ordered_jump (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K) (hb : C.Payable A K)
    (hg : 1000*D ≤ C.ρ y - C.ρ x) (hd : ε ≤ pdist C.metric x y) :
    ∃ j, 2*s*ε/25 ≤ (C.net A hs he K).beta j y - (C.net A hs he K).beta j x := by
  obtain ⟨j,hl,hr⟩ := C.intermediate_site he hg hd
  refine ⟨j,?_⟩
  apply (A.budget C.raw.left (hb j.val)).half_jump hs he hk <;> dsimp only [restricted]
  · rw [C.signed_left j.val x hl]
    exact neg_nonpos.mpr (pdist_nn ..)
  · rw [C.signed_right j.val y hr]
    exact pdist_nn ..
  · rw [C.signed_left j.val x hl,C.signed_right j.val y hr,pdist_sym C.metric _ x]
    linarith [pdist_tri C.metric x (C.site j.val) y]

theorem gap_jump (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K) (hb : C.Payable A K)
    (hg : 1000*D ≤ |C.ρ x - C.ρ y|) (hd : ε ≤ pdist C.metric x y) :
    ∃ j, 2*s*ε/25 ≤ |(C.net A hs he K).beta j y - (C.net A hs he K).beta j x| := by
  rcases le_total (C.ρ x) (C.ρ y) with hl|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)] at hg
    obtain ⟨j,hj⟩ := C.ordered_jump hs he hk hb hg hd
    exact ⟨j,hj.trans (le_abs_self _)⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hg
    rw [pdist_sym] at hd
    obtain ⟨j,hj⟩ := C.ordered_jump hs he hk hb hg hd
    exact ⟨j,by rw [abs_sub_comm]; exact hj.trans (le_abs_self _)⟩

end KiwiLean.R412.Threshold.Chain
