import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_minimal_cover {α : Type*} [PartialOrder α] [WellQuasiOrderedLE α] (S : Set α) :
    ∃ B : Finset α, (∀ a∈B,a∈S) ∧ ∀ x∈S,∃ a∈B,a≤x := by
  classical
  let T : Set α := {a | Minimal (·∈S) a}
  have hT : IsAntichain (·≤·) T := by
    intro a ha b hb hn he
    exact hn (le_antisymm he (hb.2 ha.1 he))
  have hF := WellQuasiOrderedLE.finite_of_isAntichain hT
  refine ⟨hF.toFinset,fun a ha => (hF.mem_toFinset.mp ha).1,?_⟩
  intro x hx
  obtain ⟨a,ha,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hx
  exact ⟨a,hF.mem_toFinset.mpr hm,ha⟩

noncomputable def latticeForm {σ : Type*} [Fintype σ] (c : σ→ℤ) (x : σ→ℕ) : ℤ :=
  ∑ i,c i*(x i:ℤ)

theorem latticeForm_add {σ : Type*} [Fintype σ] (c : σ→ℤ) (x d : σ→ℕ) :
    latticeForm c (x+d) = latticeForm c x+latticeForm c d := by
  simp only [latticeForm,Pi.add_apply,Nat.cast_add,mul_add,Finset.sum_add_distrib]

noncomputable def cellSlack {σ τ : Type*} [Fintype σ]
    (A : τ→σ→ℤ) (b : τ→ℤ) (x : σ→ℕ) : (σ→ℕ)×(τ→ℕ) :=
  (x,fun i => (latticeForm (A i) x-b i).toNat)

theorem affine_lattice_cell_finite_translates {σ τ : Type*} [Fintype σ] [Fintype τ]
    (A : τ→σ→ℤ) (b : τ→ℤ) :
    ∃ B : Finset (σ→ℕ), (∀ w∈B,∀ i,b i≤latticeForm (A i) w) ∧
      ∀ x : σ→ℕ, (∀ i,b i≤latticeForm (A i) x) ↔
        ∃ w∈B,∃ d : σ→ℕ,x=w+d ∧ ∀ i,0≤latticeForm (A i) d := by
  classical
  let S : Set ((σ→ℕ)×(τ→ℕ)) := cellSlack A b '' {x | ∀ i,b i≤latticeForm (A i) x}
  obtain ⟨T,hT,hCov⟩ := finite_minimal_cover S
  let B := T.image Prod.fst
  have hw (w : σ→ℕ) (hw : w∈B) : ∀ i,b i≤latticeForm (A i) w := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨s,hs,rfl⟩ := hT t ht
    exact hs
  refine ⟨B,hw,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t,ht,h₀⟩ := hCov (cellSlack A b x) ⟨x,hx,rfl⟩
    obtain ⟨w,hwc,rfl⟩ := hT t ht
    have H₁ : ∀ j,w j≤x j := h₀.1
    let d (j : σ) := x j-w j
    have hd : x=w+d := by
      funext j
      exact (Nat.add_sub_of_le (H₁ j)).symm
    refine ⟨w,Finset.mem_image.mpr ⟨cellSlack A b w,ht,rfl⟩,d,hd,?_⟩
    intro i
    have HH : (latticeForm (A i) w-b i).toNat≤(latticeForm (A i) x-b i).toNat := h₀.2 i
    have HL := hwc i
    have HR := hx i
    have He : latticeForm (A i) w≤latticeForm (A i) x := by omega
    rw [hd,latticeForm_add] at He
    omega
  · rintro ⟨w,hw',d,rfl,hd⟩ i
    rw [latticeForm_add]
    exact (hw w hw' i).trans (le_add_of_nonneg_right (hd i))

#print axioms affine_lattice_cell_finite_translates
end KiwiLean.P3a
