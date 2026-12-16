import KiwiLean.R404.TriangularShortcutSixArms
import KiwiLean.R404.TriangularCylinderHarris

/-! R404 SHORTCUTS §2. Exact annular witnesses: cut the retained
arms after their last visit to the inner box. The resulting literal
six-arm event is measurable with a finite color support. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def AnnularShortcutSixArms (ω : Config) (c : Site) (r t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 4 ⊕ Fin 2)
    (fun i => (SixArmColors ω i) ∩ {z | r ≤ latticeDist c z}) c r t)

private theorem walk_suffix_from_inner_layer {U : Set Site} {c x y : Site} {r : ℕ}
    (h : Walk U x y) (hx : x ∈ boxAround c r) (hy : r < latticeDist c y) :
    ∃ z, latticeDist c z = r ∧ Walk (U ∩ {a | r ≤ latticeDist c a}) z y := by
  let D := {z | r < latticeDist c z}
  rcases h.symm.stay_or_first_exit (D := D) hy with hs | ⟨u,v,hu,huv,hv,hov⟩
  · exact ((not_lt_of_ge (show latticeDist c x ≤ r from hx)) (show r < latticeDist c x from (Walk.target_mem hs).2)).elim
  · have hU : r < latticeDist c u := (Walk.target_mem hu).2
    have hV : latticeDist c v ≤ r := le_of_not_gt hov
    have hh := (latticeDist_triangle c v u).trans
      (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm huv)))
    have he : latticeDist c v = r := by omega
    have hW : Walk (U ∩ {a | r ≤ latticeDist c a}) y u :=
      hu.mono (inter_subset_inter Subset.rfl (fun _ hz => (show r < latticeDist c _ from hz).le))
    exact ⟨v,he,(hW.tail huv ⟨hv,he.ge⟩).symm⟩

theorem annularShortcutSixArms_of_sixArms {ω : Config} {c : Site} {r t : ℕ}
    (hrt : r < t) (h : HasShortcutSixArms ω c r t) : AnnularShortcutSixArms ω c r t := by
  obtain ⟨A⟩ := h
  have H (i : Fin 4 ⊕ Fin 2) : ∃ z, latticeDist c z = r ∧
      Walk (A.region i ∩ {a | r ≤ latticeDist c a}) z (A.target i) :=
    walk_suffix_from_inner_layer (A.walk i) (A.starts i) (by rw [A.ends i]; exact hrt)
  choose src hSrc hWalk using H
  refine ⟨⟨fun i => A.region i ∩ {a | r ≤ latticeDist c a},src,A.target,?_,?_,?_,A.ends,hWalk⟩⟩
  · exact fun i j hij => (A.disjoint hij).mono inter_subset_left inter_subset_left
  · exact fun i _ hx => ⟨⟨(A.colored i hx.1).1,hx.2⟩,(A.colored i hx.1).2⟩
  · exact fun i => (hSrc i).le

theorem readsColors_annularShortcutSixArms (c : Site) (r t : ℕ) :
    ReadsColors (boxAround c t) {ω | AnnularShortcutSixArms ω c r t} := by
  intro ω ω' he
  suffices H : ∀ (ω₁ ω₂ : Config), EqOn ω₁ ω₂ (boxAround c t) →
      AnnularShortcutSixArms ω₁ c r t → AnnularShortcutSixArms ω₂ c r t from
    ⟨H ω ω' he,H ω' ω he.symm⟩
  rintro ω₁ ω₂ hh ⟨A⟩
  refine ⟨⟨A.region,A.source,A.target,A.disjoint,?_,A.starts,A.ends,A.walk⟩⟩
  rintro (i|i) z hz
  · have h := A.colored (Sum.inl i) hz
    exact ⟨⟨(hh h.2).symm.trans h.1.1,h.1.2⟩,h.2⟩
  · have h := A.colored (Sum.inr i) hz
    exact ⟨⟨(hh h.2).symm.trans h.1.1,h.1.2⟩,h.2⟩

theorem measurableSet_annularShortcutSixArms (c : Site) (r t : ℕ) :
    MeasurableSet {ω | AnnularShortcutSixArms ω c r t} :=
  (readsColors_annularShortcutSixArms c r t).measurableSet (finite_boxAround c t)

#print axioms annularShortcutSixArms_of_sixArms
#print axioms measurableSet_annularShortcutSixArms

end KiwiLean.R404.Triangular
