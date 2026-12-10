module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Basic.Real.Basic

/-! Finite relaxation of separating halfspaces. -/
public section
namespace KiwiLean.Wave2_6

open Finset

/-- Over a finite set of excluded points, move the cuts outward until each
retained cut has a distinct contact point strictly inside every other cut. -/
theorem tighten_finite_cuts {I Z : Type*} (score : I → Z → ℝ) (cut : I → ℝ)
    (J : Finset I) (Y : Finset Z)
    (hcov : ∀ z ∈ Y, ∃ j ∈ J, cut j ≤ score j z) :
    ∃ W : Finset (I × Z),
      (∀ p ∈ W, p.1 ∈ J ∧ p.2 ∈ Y ∧ cut p.1 ≤ score p.1 p.2) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → score p.1 q.2 < score p.1 p.2) ∧
      (∀ z ∈ Y, ∃ p ∈ W, score p.1 p.2 ≤ score p.1 z) := by
  classical
  induction J using Finset.induction_on generalizing Y with
  | empty =>
    exact ⟨∅, by simp, by simp, fun z hz => by simpa using hcov z hz⟩
  | @insert j J hj ih =>
    let Y' := Y.filter (fun z => score j z < cut j)
    have hc' : ∀ z ∈ Y', ∃ i ∈ J, cut i ≤ score i z := by
      intro z hz
      obtain ⟨hy, hs⟩ := mem_filter.mp hz
      obtain ⟨i, hi, hcut⟩ := hcov z hy
      rcases mem_insert.mp hi with rfl | hi
      · exact False.elim (hs.not_ge hcut)
      · exact ⟨_, hi, hcut⟩
    obtain ⟨W,hW,hs,hc⟩ := ih Y' hc'
    let R := Y.filter fun z => ∀ p ∈ W, score p.1 z < score p.1 p.2
    have hbase (p) (hp : p ∈ W) : p.1 ∈ insert j J ∧ p.2 ∈ Y ∧ cut p.1 ≤ score p.1 p.2 :=
      ⟨mem_insert_of_mem (hW _ hp).1, (mem_filter.mp (hW _ hp).2.1).1, (hW _ hp).2.2⟩
    have hcovered (z) (hz : z ∈ Y) (hr : z ∉ R) : ∃ p ∈ W, score p.1 p.2 ≤ score p.1 z := by
      simpa [R,hz] using hr
    by_cases hr : R.Nonempty
    · obtain ⟨w,hw,hmin⟩ := Set.exists_min_image (R : Set Z) (score j) R.finite_toSet hr
      have hwcut : cut j ≤ score j w := by
        by_contra! h
        obtain ⟨p,hp,ht⟩ := hc w (mem_filter.mpr ⟨(mem_filter.mp hw).1,h⟩)
        exact ((mem_filter.mp hw).2 p hp).not_ge ht
      refine ⟨insert (j,w) W, ?_, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact ⟨mem_insert_self _ _, (mem_filter.mp hw).1, hwcut⟩
        · exact hbase _ hp
      · intro p hp q hq hn
        rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
        · exact False.elim (hn rfl)
        · exact ((mem_filter.mp (hW _ hq).2.1).2).trans_le hwcut
        · exact (mem_filter.mp hw).2 _ hp
        · exact hs _ hp _ hq hn
      · intro z hz
        by_cases h : z ∈ R
        · exact ⟨_,mem_insert_self _ _,hmin _ h⟩
        · obtain ⟨p,hp,hh⟩ := hcovered z hz h
          exact ⟨_,mem_insert_of_mem hp,hh⟩
    · exact ⟨W,hbase,hs,fun z hz => hcovered z hz (fun hm => hr ⟨z,hm⟩)⟩

#print axioms tighten_finite_cuts
end KiwiLean.Wave2_6
