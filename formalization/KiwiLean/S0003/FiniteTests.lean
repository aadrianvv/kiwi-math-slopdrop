import KiwiLean.S0003.GroupTests
import KiwiLean.S0003.ChartRepresentative

/-! Eliminating the finite no-hit test from the hypotheses of
the separated-tuple estimate. Only joint vacant sets remain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Mesh
open Arrangement

variable {α Ω : Type*} [LinearOrder α] {d : ℕ} (A : α → Set Ω)
    (s : Finset α) (u : s → Coord d → α)

def additions (Y : s → Finset (Coord d)) :=
  s ∪ Finset.univ.biUnion (fun i : s => (Y i).image (u i))

lemma joint_additions (Y : s → Finset (Coord d)) :
    joint A (additions s u Y) =
      hitGroup (fun i : s => A i) (fun i t => A (u i t)) Y := by
  ext w
  constructor
  · intro p i
    refine ⟨mem_iInter₂.mp p i.val (Finset.mem_union.mpr (Or.inl i.property)),fun x hx =>
      mem_iInter₂.mp p (u i x) ?_⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩))
  intro p
  apply mem_iInter₂.mpr
  intro i hi
  rcases Finset.mem_union.mp hi with a|a
  · exact (p ⟨i,a⟩).1
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp a
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
  exact (p j).2 x hx

lemma joint_exclusions {T : α → Finset α} {Z : Finset (Coord d)}
    (e : ∀ i : s, T i = Z.image (u i)) :
    joint (test A T) s =
      missGroup (fun i : s => A i) (fun i t => A (u i t)) Z := by
  ext w
  constructor
  · intro h i
    have H := mem_iInter₂.mp h i.val i.property
    exact ⟨H.1,fun x hx => H.2 _ (by rw [e i];exact Finset.mem_image_of_mem _ hx)⟩
  intro h
  apply mem_iInter₂.mpr
  intro i hi
  refine ⟨(h ⟨i,hi⟩).1,fun y hy => ?_⟩
  rw [show T i = _ from e ⟨i,hi⟩] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact (h ⟨i,hi⟩).2 x hx

def jointFactor (D : α → Chart d) (i : α) (Y : Finset (Coord d)) :=
  exp (-betaRate d * ∫ θ, large Y ((normal θ).comp (D i)) ∂uniform d)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem finite_test_error (hd : 3 ≤ d) {T : α → Finset α} {S : Finset (Label d)}
    {D : α → Chart d} {c b ε : ℝ} (m : ∀ i, MeasurableSet (A i))
    (e : ∀ i : s, T i = (testOffsets c S).image (u i))
    (bound : ∀ Y : s → Finset (Coord d), (∀ i, Y i ⊆ testOffsets c S) →
      |P.real (joint A (additions s u Y)) / b - ∏ i : s, jointFactor D i (Y i)| ≤ ε) :
    |P.real (joint (test A T) s) / b - ∏ i ∈ s, offsetTest c S (D i)| ≤
      (2:ℝ)^((testOffsets c S).card * s.card) * ε := by
  simp_rw [joint_additions] at bound
  have B := group_error P (A := fun i : s => A i) (B := fun i t => A (u i t))
    (fun i => m i) (fun i t => m _) (testOffsets c S)
    (fun i Y => jointFactor D i Y) bound
  rw [joint_exclusions A s u e,←Finset.prod_attach]
  simp_rw [offset_formula hd]
  rw [Fintype.card_coe] at B
  exact B

end Mesh
end KiwiLean.S0003
