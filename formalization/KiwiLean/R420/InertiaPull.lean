module

public import KiwiLean.R420.Inertia

public section

/-! # Transporting inertia along maps of representative spaces -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module
set_option autoImplicit false

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D] [Module ℝ E] [Module ℝ D]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    {L : E →ₗ[ℝ] D} {P Q : Submodule ℝ E} {p n : ℕ}

@[expose] def pos (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :=
  sigPos (LinearMap.BilinMap.toQuadraticMap B)

@[expose] def neg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :=
  sigNeg (LinearMap.BilinMap.toQuadraticMap B)

theorem own (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Inertia B (pos B) (neg B) := ⟨rfl,rfl⟩

theorem Positive.map (h : Positive B P)
    (cmp : ∀ x, 0 < B x x → 0 < C (L x) (L x)) :
    Positive C (P.map L) ∧ finrank ℝ (P.map L) = finrank ℝ P := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ nz
    exact cmp x (h x hx (fun eq => nz (eq.symm ▸ map_zero L)))
  have inj : Function.Injective (L.comp P.subtype) := by
    intro x y e
    by_contra ne
    have d : x.val-y.val ≠ 0 := fun z => ne (Subtype.ext (sub_eq_zero.mp z))
    have lt := cmp _ (h _ (P.sub_mem x.property y.property) d)
    rw [map_sub,show L x.val = L y.val from e,sub_self,map_zero] at lt
    exact lt_irrefl _ lt
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_comp,Submodule.range_subtype] at rank

theorem Positive.nonneg (h : Positive B P) (x : E) (hx : x ∈ P) : 0 ≤ B x x := by
  by_cases z : x = 0
  · simp [z]
  exact (h x hx z).le

theorem Positive.disjoint (h : Positive B P) (orth : ∀ x ∈ P, ∀ y ∈ Q, B x y = 0) :
    Disjoint P Q := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra nz
  exact (h _ hx nz).ne' (orth _ hx _ hy)

theorem Positive.sup (h : Positive B P) (k : Positive B Q)
    (sym : ∀ x y, B x y = B y x) (orth : ∀ x ∈ P, ∀ y ∈ Q, B x y = 0) :
    Positive B (P ⊔ Q) := by
  intro a ha nz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add B,LinearMap.add_apply,map_add,map_add,sym y x,orth x hx y hy,add_zero,zero_add]
  by_cases z : x = 0
  · rw [z,zero_add] at nz
    exact add_pos_of_nonneg_of_pos (h.nonneg _ hx) (k _ hy nz)
  exact add_pos_of_pos_of_nonneg (h _ hx z) (k.nonneg _ hy)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

theorem Positive.rank_sup (h : Positive B P) (orth : ∀ x ∈ P, ∀ y ∈ Q, B x y = 0) :
    finrank ℝ ↥(P ⊔ Q : Submodule ℝ E) = finrank ℝ P + finrank ℝ Q := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [(h.disjoint orth).eq_bot,finrank_bot,add_zero] at eq

theorem compare (cmp : ∀ x, 0 < B x x → 0 < C (L x) (L x)) : pos B ≤ pos C := by
  obtain ⟨P,r,h⟩ := (own B).spaces.1
  obtain ⟨k,s⟩ := h.map cmp
  exact (s.trans r).ge.trans (positive_bound k)

theorem along (cmp : ∀ x, B x x = C (L x) (L x)) : pos B ≤ pos C ∧ neg B ≤ neg C := by
  constructor
  · exact compare (L:=L) (fun x => (cmp x) ▸ id)
  have tr (x) : 0 < (-B) x x → 0 < (-C) (L x) (L x) := by
    change 0 < -B x x → 0 < -C (L x) (L x)
    rw [cmp]
    exact id
  obtain ⟨P,r,h⟩ := (own B).spaces.2
  obtain ⟨k,s⟩ := h.map tr
  exact (s.trans r).ge.trans (negative_bound k)

theorem indices (onto : Function.Surjective L) (cmp : ∀ x, B x x = C (L x) (L x)) :
    pos B = pos C ∧ neg B = neg C := by
  obtain ⟨s,h⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have rev (y) : C y y = B (s y) (s y) := by
    rw [cmp,show L (s y) = y from DFunLike.congr_fun h y]
  obtain ⟨a,b⟩ := along cmp
  obtain ⟨c,d⟩ := along rev
  exact ⟨le_antisymm a c,le_antisymm b d⟩

theorem pullback (onto : Function.Surjective L) (cmp : ∀ x, B x x = C (L x) (L x)) :
    Inertia B p n ↔ Inertia C p n := by
  change pos B = p ∧ neg B = n ↔ pos C = p ∧ neg C = n
  obtain ⟨a,b⟩ := indices onto cmp
  rw [a,b]

theorem sum (sym : ∀ x y, B x y = B y x) : pos B + neg B = finrank ℝ B.range :=
  sum_rank sym

theorem rank_pullback (onto : Function.Surjective L) (cmp : ∀ x, B x x = C (L x) (L x))
    (sym : ∀ x y, B x y = B y x) (sym' : ∀ x y, C x y = C y x) :
    finrank ℝ B.range = finrank ℝ C.range := by
  obtain ⟨a,b⟩ := indices onto cmp
  rw [← sum sym,← sum sym',a,b]

#print axioms pullback
#print axioms rank_pullback
end KiwiLean.R420.Signature
