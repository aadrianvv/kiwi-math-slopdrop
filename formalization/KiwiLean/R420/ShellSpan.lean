module

public import KiwiLean.R420.Shell

public section

/-! # The restriction monomials span each degree of the reduced ring -/

noncomputable section
namespace KiwiLean.R420.Shell
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ}
    {Δ : Complex V} {θ : Fin d → V → ℝ}
    (S : Shell Δ d) (interp : Interpolates Δ θ)

local notation "F" => Facet Δ d
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "m" => square Δ θ

variable (θ)
@[expose] def gen (k : ℕ) (s : F) : A := if (S.R s).card = k then m (S.R s) else 0
variable {θ}

include interp

private theorem face_span (k : ℕ) (T : Finset V) (size : T.card = k) :
    m T ∈ Submodule.span ℝ (Set.range (S.gen θ k)) := by
  classical
  let M := Submodule.span ℝ (Set.range (S.gen θ k))
  by_contra bad
  have ft : Δ.face T := by
    by_contra nf
    exact bad (by rw [nonface_zero nf]; exact M.zero_mem)
  obtain ⟨s,a,b⟩ := S.cover T ft
  let I := Finset.univ.filter fun u : F =>
    ∃ t, S.R u ⊆ t ∧ t ⊆ u.val ∧ t.card = k ∧ m t ∉ M
  obtain ⟨u,hu,low⟩ := Finset.exists_min_image I S.height
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,a,b,size,bad⟩⟩
  obtain ⟨t,rt,tu,card,no⟩ := (Finset.mem_filter.mp hu).2
  have small : (S.R u).card < t.card := by
    by_contra! h
    have mem : S.gen θ k u ∈ M := Submodule.subset_span (Set.mem_range_self u)
    apply no
    simpa [gen,Finset.eq_of_subset_of_card_le rt h,card] using mem
  obtain ⟨x,xt,nx⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  let r := t.erase x
  have rt' : S.R u ⊆ r := fun j hj => Finset.mem_erase.mpr
    ⟨fun e => nx (e ▸ hj),rt hj⟩
  have ru : r ⊆ u.val := (Finset.erase_subset _ _).trans tu
  obtain ⟨c,hc,rel⟩ := relation (θ:=θ) interp u.property.1 (fun i => if i = x then 1 else 0)
  have z := congrArg (m r * ·) rel
  rw [mul_zero,Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    hc x (tu xt),ite_eq_left rfl,one_smul,add_eq_zero_iff_eq_neg] at z
  have ins (i : V) (hi : i ∉ r) : m r * vertex Δ θ i = m (insert i r) := by
    rw [square,square,Finset.prod_insert hi,mul_comm]
  rw [ins _ (Finset.notMem_erase _ _),Finset.insert_erase xt] at z
  apply no
  rw [z]
  apply M.neg_mem
  apply M.sum_mem
  intro i hi
  by_cases iu : i ∈ u.val
  · rw [hc _ iu,ite_eq_right (Finset.mem_erase.mp hi).1,zero_smul,mul_zero]
    exact M.zero_mem
  have ir : i ∉ r := fun h => iu (ru h)
  rw [mul_smul_comm,ins i ir]
  apply M.smul_mem
  by_cases f : Δ.face (insert i r)
  · obtain ⟨v,a',b'⟩ := S.cover _ f
    have diff : v ≠ u := fun e => iu (e ▸ b' (Finset.mem_insert_self _ _))
    apply Classical.byContradiction
    intro nv
    apply (S.high _ _ (rt'.trans ((Finset.subset_insert _ _).trans b')) diff).not_ge
    apply low
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,a',b',?_,nv⟩
    rw [Finset.card_insert_of_notMem ir,Finset.card_erase_add_one xt,card]
  rw [nonface_zero f]
  exact M.zero_mem

theorem span (k : ℕ) :
    U ^ k ≤ Submodule.span ℝ (Set.range (S.gen θ k)) := by
  apply (power_le_faces interp k).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨T,ht,rfl⟩
  exact S.face_span interp _ _ ht

theorem top_span {s : F} (hs : S.R s = s.val) : U ^ d ≤ ℝ ∙ m s.val := by
  apply (S.span interp d).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  rw [gen]
  by_cases h : (S.R u).card = d
  · have eq := Finset.eq_of_subset_of_card_le (S.sub u) (u.property.2.trans h.symm).le
    rw [ite_eq_left h,eq,S.top_unique eq hs]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [ite_eq_right h]
  exact Submodule.zero_mem _

#print axioms top_span
end KiwiLean.R420.Shell
