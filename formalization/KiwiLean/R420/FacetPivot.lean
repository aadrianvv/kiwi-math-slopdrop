module

public import KiwiLean.R420.FacetRows
import Mathlib.Tactic.Linarith

public section

/-! # Facet completion and exchange at any prescribed vertex -/
noncomputable section
namespace KiwiLean.R420.Facet
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ} (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (rank : finrank ℝ (Submodule.span ℝ (Set.range θ)) = d)

local notation "H" => Submodule.span ℝ (Set.range θ)
local notation "F" => Facet Δ d

include p z

private theorem extend {s : Finset V} (face : Δ.face s) {g : V → ℝ} (hg : g ∈ H)
    (ne : g ≠ 0) (zero : ∀ i ∈ s, g i = 0) :
    ∃ i, 0 < g i ∧ Δ.face (insert i s) := by
  have neg : ∃ i, g i < 0 := by
    by_contra! h
    exact ne (z _ hg h)
  have pos : ∃ i, 0 < g i := by
    by_contra! h
    exact (neg_ne_zero.mpr ne) (z _ (Submodule.neg_mem _ hg) (fun i => neg_nonneg.mpr (h i)))
  rcases p.pivot (Section.angular_le θ hg) face zero pos with e | a
  · exact e
  obtain ⟨i,hi⟩ := neg
  exact (hi.not_ge (a i (fun mem => hi.ne (zero i mem))).le).elim

theorem across (s : F) (i : V) (hi : i ∈ s.val) :
    ∃ t : F, t ≠ s ∧ s.val.erase i ⊆ t.val := by
  obtain ⟨g,hg,h⟩ := row (Section.interpolate p z) s.property.1 (fun j => if j = i then -1 else 0)
  have gi := (h i hi).trans (ite_eq_left rfl)
  have ne : g ≠ 0 := fun e => neg_ne_zero.mpr one_ne_zero (gi.symm.trans (congrFun e _))
  have sub := Finset.erase_subset i s.val
  have zero (j) (hj : j ∈ s.val.erase i) : g j = 0 :=
    (h j (sub hj)).trans (ite_eq_right (Finset.mem_erase.mp hj).1)
  obtain ⟨j,hj,f⟩ := extend p z (Δ.down sub s.property.1) hg ne zero
  have miss : j ∉ s.val := by
    intro js
    rw [h _ js] at hj
    split at hj <;> linarith
  have jr : j ∉ s.val.erase i := fun mem => miss (sub mem)
  let t : F := ⟨_,f,by rw [Finset.card_insert_of_notMem jr,Finset.card_erase_add_one hi,s.property.2]⟩
  have jt : j ∈ t.val := Finset.mem_insert_self _ _
  exact ⟨t,fun e => miss (e ▸ jt),Finset.subset_insert _ _⟩

include rank in
theorem complete {s : Finset V} (face : Δ.face s) : ∃ t : F, s ⊆ t.val := by
  classical
  let I := Finset.univ.filter fun r : Finset V => s ⊆ r ∧ Δ.face r
  obtain ⟨t,ht,high⟩ := Finset.exists_max_image I Finset.card
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,face⟩⟩
  obtain ⟨st,ft⟩ := (Finset.mem_filter.mp ht).2
  have le := bound (Section.interpolate p z) rank ft
  by_cases eq : t.card = d
  · exact ⟨⟨t,ft,eq⟩,st⟩
  have small : (read θ t).ker ≠ ⊥ := by
    intro bad
    have up := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp bad)
    rw [rank,finrank_pi,Fintype.card_coe] at up
    omega
  obtain ⟨g,hg,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot small
  have zero (i) (hi : i ∈ t) : g.val i = 0 := congrFun (LinearMap.mem_ker.mp hg) ⟨i,hi⟩
  obtain ⟨i,hi,h⟩ := extend p z ft g.property (fun e => ne (Subtype.ext e)) zero
  have mem : insert i t ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,st.trans (Finset.subset_insert _ _),h⟩
  have ext := high _ mem
  rw [Finset.card_insert_of_notMem (show i ∉ t from fun e => hi.ne' (zero _ e))] at ext
  omega

omit [Fintype V] [DecidableEq V] in
theorem expose {s : Finset V} (face : Δ.face s) :
    ∃ a ∈ H, (∀ i ∈ s, a i = 1) ∧ ∀ i ∉ s, a i < 1 := by
  obtain ⟨f,hf,nonneg,⟨v,hv⟩,eq⟩ := (p s).mp face
  obtain ⟨c,b,hb,rfl⟩ := Section.split hf
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at nonneg hv eq
  have pos : 0 < c := by
    by_contra! nn
    have e := z _ hb (fun i => by linarith [nonneg i])
    rw [e,Pi.zero_apply] at hv
    linarith
  refine ⟨(-c⁻¹) • b,Submodule.smul_mem _ _ hb,?_,?_⟩
  · intro i hi
    rw [Pi.smul_apply,smul_eq_mul,eq_neg_of_add_eq_zero_right ((eq i).mp hi),
      neg_mul_neg,inv_mul_cancel₀ pos.ne']
  intro i hi
  have good := lt_of_le_of_ne (nonneg i) (fun e => hi ((eq i).mpr e.symm))
  rw [Pi.smul_apply,smul_eq_mul,neg_mul,← mul_neg,← div_eq_inv_mul,div_lt_iff₀ pos]
  linarith

#print axioms complete
#print axioms across
end KiwiLean.R420.Facet
