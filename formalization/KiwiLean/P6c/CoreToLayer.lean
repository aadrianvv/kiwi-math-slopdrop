import KiwiLean.P6c.StructureCore
import KiwiLean.P6c.JoinCounts
import KiwiLean.P6c.OrientationLoss
import KiwiLean.P6c.LayerTranspose

/-! From the extracted finite core to an actual two-layer comparison problem.
The chosen incidences include every comparable center–leaf pair. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def coreSplit (C : Finset V) : (↥C ⊕ ↥(Cᶜ)) ≃ V :=
  let j : ↥(Cᶜ) ≃ {x : V // x ∉ C} :=
    { toFun := fun x ↦ ⟨x.val,mem_compl.mp x.property⟩
      invFun := fun x ↦ ⟨x.val,mem_compl.mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (Equiv.sumCongr (Equiv.refl ↥C) j).trans (Equiv.sumCompl (fun x ↦ x ∈ C))

variable [PartialOrder V]

def coreIncidence (C : Finset V) (b : ↥(Cᶜ)) : Finset ↥C :=
  univ.filter (fun a ↦ a.val < b.val ∨ b.val < a.val)

def coreLower (C : Finset V) : Finset ↥C :=
  univ.filter (fun a ↦ ∀ y ∈ nbr Cᶜ a.val, a.val < y)

def coreGood (C : Finset V) : Finset ↥(Cᶜ) :=
  univ.filter (fun b ↦ b.val ∈ good C)

def coreExcess (C : Finset V) : ℕ :=
  comparisonCount ↥C + comparisonCount ↥(Cᶜ)

def coreDefect (C : Finset V) : Prop :=
  ((coreLower C).Nonempty ∧ ∃ a : ↥C, a ∉ coreLower C) ∨
    (∃ x y : ↥C, x < y) ∨ (∃ x y : ↥(Cᶜ), x < y)

@[simp] theorem mem_coreIncidence {C : Finset V} {a : ↥C} {b : ↥(Cᶜ)} :
    a ∈ coreIncidence C b ↔ a.val < b.val ∨ b.val < a.val := by
  simp [coreIncidence]

theorem core_degree (C : Finset V) (a : ↥C) :
    layerDegree (coreIncidence C) a = (nbr Cᶜ a.val).card := by
  rw [← transposeLayer_card]
  apply Finset.card_bij (fun b _ ↦ b.val)
  · intro b hb
    exact mem_nbr.mpr ⟨b.property,mem_coreIncidence.mp ((mem_transposeLayer _ _ _).mp hb)⟩
  · intro b _ c _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hy,hxy⟩ := mem_nbr.mp hy
    exact ⟨⟨y,hy⟩,(mem_transposeLayer _ _ _).mpr (mem_coreIncidence.mpr hxy),rfl⟩

theorem coreGood_card (C : Finset V) : (coreGood C).card = (good C).card := by
  apply Finset.card_bij (fun b _ ↦ b.val)
  · intro b hb
    exact (mem_filter.mp hb).2
  · intro b _ c _ h
    exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y,(good_spec hy).1⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩

theorem coreGood_incidence {C : Finset V} (b : ↥(Cᶜ)) (hb : b ∈ coreGood C) (a : ↥C) :
    a ∈ coreIncidence C b := by
  have h : b.val ∈ good C := (mem_filter.mp hb).2
  exact mem_coreIncidence.mpr (mem_nbr.mp ((good_spec h).2.1 a.val a.property)).2

/-- The gap to the target comparison count is exactly the number of
internal comparisons, with no error term and no double-counting. -/
theorem core_total (C : Finset V) :
    (∑ a, layerDegree (coreIncidence C) a) + coreExcess C = comparisonCount V := by
  let J : {p : ↥C × ↥(Cᶜ) // p.1.val < p.2.val ∨ p.2.val < p.1.val} ≃
      (Σ a : ↥C, ↥(transposeLayer (coreIncidence C) a)) :=
    { toFun := fun p ↦ ⟨p.val.1,⟨p.val.2,
        (mem_transposeLayer _ _ _).mpr (mem_coreIncidence.mpr p.property)⟩⟩
      invFun := fun p ↦ ⟨(p.1,p.2.val),
        mem_coreIncidence.mp ((mem_transposeLayer _ _ _).mp p.2.property)⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
      right_inv := by rintro ⟨a,⟨b,h⟩⟩; rfl }
  rw [Join.comparison_decomposition C,Fintype.card_congr J,Fintype.card_sigma,
    coreExcess,add_comm]
  simp only [Fintype.card_coe,transposeLayer_card]

variable {r q K : ℕ} {C : Finset V}

theorem Core.degree_bounds (H : Core r q K C) (a : ↥C) :
    q ≤ layerDegree (coreIncidence C) a ∧
      layerDegree (coreIncidence C) a ≤ Fintype.card ↥(Cᶜ) := by
  rw [core_degree,Fintype.card_coe]
  exact ⟨H.leaf_degree a.property,card_le_card (filter_subset _ _)⟩

theorem Core.good_lower (H : Core r q K C) : q ≤ (coreGood C).card := by
  rw [coreGood_card]
  exact H.common

theorem Core.excess_bound (H : Core r q K C) : coreExcess C ≤ r*r + 2*K*K := by
  have hh : (edges C).card ≤ C.card*C.card := by
    exact (card_le_card (filter_subset _ (C ×ˢ C))).trans_eq (Finset.card_product _ _)
  rw [H.size_eq] at hh
  rw [coreExcess,← edges_card C,← edges_card Cᶜ]
  exact add_le_add hh H.sparse

theorem core_lower_le (b : ↥(Cᶜ)) (a : ↥C) (ha : a ∈ coreIncidence C b)
    (hd : a ∈ coreLower C) : a.val ≤ b.val := by
  have hb : b.val ∈ nbr Cᶜ a.val := mem_nbr.mpr ⟨b.property,mem_coreIncidence.mp ha⟩
  have hl : ∀ y ∈ nbr Cᶜ a.val, a.val < y := (mem_filter.mp hd).2
  exact (hl _ hb).le

theorem Core.upper_le (H : Core r q K C) (b : ↥(Cᶜ)) (a : ↥C)
    (ha : a ∈ coreIncidence C b) (hd : a ∉ coreLower C) : b.val ≤ a.val := by
  have hb : b.val ∈ nbr Cᶜ a.val := mem_nbr.mpr ⟨b.property,mem_coreIncidence.mp ha⟩
  have hu := (H.aligned a.val a.property).resolve_left
    (fun h ↦ hd (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (hu _ hb).le

/-- No external labeling or incidence hypotheses remain. -/
theorem Core.incidence_loss (H : Core r q K C) (hbad : coreDefect C)
    (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    (KiwiLean.P6a.extensions V:ℝ)/n.factorial +
      ((coreGood C).card:ℝ)/(2*(4*(n:ℝ)+(coreGood C).card)) / (4*(n:ℝ))^Fintype.card ↥C ≤
      (layerExtensionCount (coreIncidence C):ℝ)/n.factorial :=
  orientation_loss (coreSplit C) (coreIncidence C) (coreLower C)
    core_lower_le H.upper_le (coreGood C) coreGood_incidence hbad hn

#print axioms core_total
#print axioms Core.incidence_loss
end
end KiwiLean.P6c.Structure
