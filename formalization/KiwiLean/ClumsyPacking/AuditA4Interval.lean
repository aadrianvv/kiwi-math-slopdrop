import KiwiLean.ClumsyPacking.AuditA4FiberSteps
import Mathlib.Data.Int.Interval

namespace KiwiLean.AuditA4
open SimpleGraph

theorem walk_hits_int {V : Type*} {A : SimpleGraph V} (f : V → ℤ)
    (h : ∀ ⦃u v⦄, A.Adj u v → f v≤f u+1) {u v : V} (p : A.Walk u v)
    (m : ℤ) (hu : f u≤m) (hv : m≤f v) : ∃ w, f w=m := by
  induction p with
  | nil => exact ⟨_,le_antisymm hu hv⟩
  | @cons a b c hab p ih =>
    by_cases H : m=f a
    · exact ⟨a,H.symm⟩
    · exact ih (by linarith [h hab,show f a+1≤m by omega]) hv

theorem connected_int_image_interval {V : Type*} [Fintype V] {A : SimpleGraph V}
    (hA : A.Connected) (f : V → ℤ) (h : ∀ ⦃u v⦄, A.Adj u v → f v≤f u+1) :
    ∃ a b : ℤ, a≤b ∧ Finset.univ.image f=Finset.Icc a b := by
  let S := Finset.univ.image f
  have hn : S.Nonempty := by
    obtain ⟨v⟩ := hA.nonempty
    exact ⟨f v,Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
  refine ⟨S.min' hn,S.max' hn,Finset.min'_le _ _ (Finset.max'_mem S hn),?_⟩
  ext m
  change m∈S ↔ _
  rw [Finset.mem_Icc]
  constructor
  · intro hm
    exact ⟨Finset.min'_le _ _ hm,Finset.le_max' _ _ hm⟩
  · intro hm
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (Finset.max'_mem S hn)
    obtain ⟨p⟩ := hA a b
    obtain ⟨w,hw⟩ := walk_hits_int f h p m (ha ▸ hm.1) (hb ▸ hm.2)
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ w,hw⟩

theorem finite_interval_of_connected_injective {V : Type*} [Fintype V] {A : SimpleGraph V}
    (hA : A.Connected) (f : V → ℤ) (hf : Function.Injective f)
    (h : ∀ ⦃u v⦄, A.Adj u v → f v≤f u+1) :
    ∃ a : ℤ, ∀ i : Fin (Fintype.card V), ∃ w, f w=a+i.val := by
  obtain ⟨a,b,hab,hI⟩ := connected_int_image_interval hA f h
  have H := congrArg Finset.card hI
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Int.card_Icc] at H
  use a
  intro i
  have hi := i.isLt
  have hi' : i.val < (b+1-a).toNat := by omega
  have hM : a+(i.val:ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [←hI] at hM
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hM
  exact ⟨w,hw⟩

#print axioms finite_interval_of_connected_injective
end KiwiLean.AuditA4
