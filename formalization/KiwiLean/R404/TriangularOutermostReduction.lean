import KiwiLean.R404.TriangularAnnularCandidate
import Mathlib.Data.Finset.Max

/-! R404: finite circuit selection and its exact outside-reading
reduction. The only supplied slot is the planar exterior-envelope
lemma for two enclosing polygons. It is not a hypothesis of record
stability, and comparable inside sets already satisfy it here. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404.Triangular.AnnularCandidate

variable {center : Site} {t : ℕ}

def IsOpen (C : AnnularCandidate center t) (ω : Config) : Prop :=
  C.boundary ⊆ openSites ω

def available (center : Site) (t : ℕ) (ω : Config) : Finset (AnnularCandidate center t) :=
  Finset.univ.filter fun C => C.IsOpen ω

theorem mem_available {ω : Config} {C : AnnularCandidate center t} :
    C ∈ available center t ω ↔ C.IsOpen ω := by simp [available]

/-- First maximize the number of hidden sites; break ties by a fixed
enumeration, not by inspecting any hidden color. -/
def score (C : AnnularCandidate center t) : ℕ :=
  Fintype.card (AnnularCandidate center t) * C.inside.ncard +
    (Fintype.equivFin (AnnularCandidate center t) C).val

theorem score_lt_of_card_lt {C D : AnnularCandidate center t}
    (h : C.inside.ncard < D.inside.ncard) : C.score < D.score := by
  let N := Fintype.card (AnnularCandidate center t)
  calc
    C.score < N * C.inside.ncard + N :=
      Nat.add_lt_add_left ((Fintype.equivFin (AnnularCandidate center t) C).isLt) _
    _ = N * (C.inside.ncard+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ N * D.inside.ncard := Nat.mul_le_mul_left N h
    _ ≤ D.score := Nat.le_add_right _ _

theorem score_injective : Injective (score (center := center) (t := t)) := by
  intro C D hs
  have he : C.inside.ncard = D.inside.ncard :=
    le_antisymm (le_of_not_gt fun h => (score_lt_of_card_lt h).ne hs.symm)
      (le_of_not_gt fun h => (score_lt_of_card_lt h).ne hs)
  apply (Fintype.equivFin (AnnularCandidate center t)).injective
  apply Fin.ext
  unfold score at hs
  rw [he] at hs
  exact Nat.add_left_cancel hs

def select (center : Site) (t : ℕ) (ω : Config) : Option (AnnularCandidate center t) :=
  if h : (available center t ω).Nonempty then
    some (Classical.choose (Finset.exists_max_image (available center t ω) score h))
  else none

theorem select_none_iff {ω : Config} :
    select center t ω = none ↔ ∀ C : AnnularCandidate center t, ¬ C.IsOpen ω := by
  unfold select
  split_ifs with h
  · have ⟨C,hC⟩ := h
    exact ⟨by simp,fun hn => (hn C (mem_available.mp hC)).elim⟩
  · exact ⟨fun _ C hC => h ⟨C,mem_available.mpr hC⟩,fun _ => rfl⟩

theorem select_some_spec {ω : Config} {C : AnnularCandidate center t}
    (h : select center t ω = some C) :
    C.IsOpen ω ∧ ∀ D : AnnularCandidate center t, D.IsOpen ω → D.score ≤ C.score := by
  unfold select at h
  split_ifs at h with hc
  · have hC := Option.some.inj h
    have hh := Classical.choose_spec (Finset.exists_max_image (available center t ω) score hc)
    rw [hC] at hh
    exact ⟨mem_available.mp hh.1,fun D hD => hh.2 D (mem_available.mpr hD)⟩

theorem select_some_of_max {ω : Config} {C : AnnularCandidate center t} (hC : C.IsOpen ω)
    (hmax : ∀ D : AnnularCandidate center t, D.IsOpen ω → D.score ≤ C.score) :
    select center t ω = some C := by
  cases h : select center t ω with
  | none => exact ((select_none_iff.mp h) C hC).elim
  | some D =>
    obtain ⟨hD,hmax'⟩ := select_some_spec h
    have hDC := score_injective (le_antisymm (hmax D hD) (hmax' C hC))
    exact congrArg some hDC

/-- The box sites actually exposed by the selector. On failure it
exposes the whole box; on success it withholds only the strict inside. -/
def exposed (center : Site) (t : ℕ) (choice : Option (AnnularCandidate center t)) : Set Site :=
  match choice with
  | none => boxAround center t
  | some C => boxAround center t \ C.inside

/-- The only planar input to exterior stability. The envelope must
enclose both candidates, and its vertices use the first circuit and
the exterior portion of the second, so no concealed color is needed. -/
def ExteriorEnvelope (center : Site) (t : ℕ) : Prop :=
  ∀ C D : AnnularCandidate center t, ∃ E : AnnularCandidate center t,
    C.inside ∪ D.inside ⊆ E.inside ∧ E.boundary ⊆ C.boundary ∪ (D.boundary \ C.inside)

theorem exteriorEnvelope_of_comparable (C D : AnnularCandidate center t)
    (h : C.inside ⊆ D.inside ∨ D.inside ⊆ C.inside) :
    ∃ E : AnnularCandidate center t,
      C.inside ∪ D.inside ⊆ E.inside ∧ E.boundary ⊆ C.boundary ∪ (D.boundary \ C.inside) := by
  rcases h with h | h
  · refine ⟨D,union_subset h Subset.rfl,fun x hx => Or.inr ⟨hx,?_⟩⟩
    exact fun hc => Set.disjoint_left.mp (D.val.inside_disjoint_vertices center) (h hc) hx
  · exact ⟨C,union_subset Subset.rfl h,subset_union_left⟩

theorem select_stable_of_exteriorEnvelope (henv : ExteriorEnvelope center t)
    {ω ω' : Config} (h : Set.EqOn ω ω' (exposed center t (select center t ω))) :
    select center t ω' = select center t ω := by
  cases hc : select center t ω with
  | none =>
    have hread : Set.EqOn ω ω' (boxAround center t) := by simpa [hc,exposed] using h
    apply select_none_iff.mpr
    intro D hd
    apply (select_none_iff.mp hc) D
    exact fun x hx => (hread (D.boundary_subset_box hx)).trans (hd hx)
  | some C =>
    obtain ⟨hopen,hmax⟩ := select_some_spec hc
    have hread : Set.EqOn ω ω' (boxAround center t \ C.inside) := by simpa [hc,exposed] using h
    apply select_some_of_max
    · intro x hx
      have hnx : x ∉ C.inside :=
        fun hi => Set.disjoint_left.mp (C.val.inside_disjoint_vertices center) hi hx
      exact (hread ⟨C.boundary_subset_box hx,hnx⟩).symm.trans (hopen hx)
    · intro D hD
      by_contra! hscore
      by_cases hsub : D.inside ⊆ C.inside
      · have hcard : C.inside.ncard ≤ D.inside.ncard := by
          by_contra! hn
          exact (Nat.not_lt_of_ge (score_lt_of_card_lt hn).le) hscore
        have hI := Set.eq_of_subset_of_ncard_le hsub hcard C.finite_inside
        have hDo : D.IsOpen ω := by
          intro x hx
          have hnx : x ∉ C.inside := by
            rw [← hI]
            exact fun hi => Set.disjoint_left.mp (D.val.inside_disjoint_vertices center) hi hx
          exact (hread ⟨D.boundary_subset_box hx,hnx⟩).trans (hD hx)
        exact (not_lt_of_ge (hmax D hDo)) hscore
      · obtain ⟨E,hInt,hBd⟩ := henv C D
        have hE : E.IsOpen ω := by
          intro x hx
          rcases hBd hx with hb | ⟨hb,hnx⟩
          · exact hopen hb
          · exact (hread ⟨D.boundary_subset_box hb,hnx⟩).trans (hD hb)
        have hss : C.inside ⊂ E.inside := lt_of_le_not_ge
          (subset_union_left.trans hInt) (fun hi => hsub (subset_union_right.trans (hInt.trans hi)))
        have hC'E := score_lt_of_card_lt (Set.ncard_lt_ncard hss E.finite_inside)
        exact (not_lt_of_ge (hmax E hE)) hC'E

#print axioms select_stable_of_exteriorEnvelope

end KiwiLean.R404.Triangular.AnnularCandidate
