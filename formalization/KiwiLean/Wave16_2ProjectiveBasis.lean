module

public import KiwiLean.Wave16_2Jones
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel

/-! Fixed projective points lying in a proper span admit a doubling
injection. In the spanning case, fixed-point representatives form a basis. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open scoped LinearAlgebra.Projectivization
open Projectivization

section Nonspanning

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If a family of projective points lies in a proper projective subspace,
translate representatives by a vector outside that subspace to obtain
a disjoint second copy. -/
theorem projective_subset_double_le [Finite (ℙ K V)] (F : Set (ℙ K V))
    (W : Submodule K V) (hW : W ≠ ⊤) (hF : ∀ x ∈ F, x.rep ∈ W) :
    2 * Nat.card F ≤ Nat.card (ℙ K V) := by
  classical
  have hex : ∃ v : V, v ∉ W := by
    by_contra h
    push Not at h
    exact hW (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨w,hw⟩ := hex
  have hOut (x : F) : x.val.rep + w ∉ W := by
    intro hx
    exact hw (by simpa using W.sub_mem hx (hF x.val x.property))
  let lifted (x : F) : ℙ K V :=
    mk K (x.val.rep+w) (fun h => hOut x (h ▸ W.zero_mem))
  have hLift : Function.Injective lifted := by
    intro x y h
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
    have hlin : (a-1) • w = x.val.rep-a • y.val.rep := by
      rw [smul_add] at ha
      calc
        _ = a • w - w := by rw [sub_smul,one_smul]
        _ = (a • y.val.rep+a • w)-a • y.val.rep-w := by abel
        _ = (x.val.rep+w)-a • y.val.rep-w := by rw [ha]
        _ = _ := by abel
    have ha' : a=1 := by
      by_contra hne
      have hne' : a-1≠0 := sub_ne_zero.mpr hne
      have hw' : (a-1) • w ∈ W := hlin.symm ▸
        W.sub_mem (hF x.val x.property) (W.smul_mem a (hF y.val y.property))
      exact hw (by simpa only [inv_smul_smul₀ hne'] using W.smul_mem (a-1)⁻¹ hw')
    rw [ha',one_smul,add_right_cancel_iff] at ha
    apply Subtype.ext
    rw [← x.val.mk_rep, ← y.val.mk_rep, mk_eq_mk_iff']
    exact ⟨1, by simpa using ha⟩
  have hsep (x y : F) : x.val ≠ lifted y := by
    intro he
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (he.symm.trans x.val.mk_rep.symm)
    exact hOut y (ha ▸ W.smul_mem a (hF x.val x.property))
  let g : F ⊕ F → ℙ K V := Sum.elim Subtype.val lifted
  have hg : Function.Injective g := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y => exact (hsep x y h).elim
    | inr x =>
      cases y with
      | inl y => exact (hsep y x h.symm).elim
      | inr y => exact congrArg Sum.inr (hLift h)
  have h := Nat.card_le_card_of_injective g hg
  simpa only [Nat.card_sum, two_mul] using h

variable {σ : K ≃+* K} {f : V →ₛₗ[σ.toRingHom] V}

/-- The chosen vector representatives of the fixed projective points. -/
def projectiveFixedReps (hf : Function.Injective f) : Set V :=
  Projectivization.rep '' {x : ℙ K V | Projectivization.map f hf x = x}

theorem projective_fixed_nonspanning [Finite (ℙ K V)] (hf : Function.Injective f)
    (hW : Submodule.span K (projectiveFixedReps hf) ≠ ⊤) :
    2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K V) := by
  exact projective_subset_double_le _ _ hW (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)

end Nonspanning

section Coordinates

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private noncomputable def projectiveLinearEquiv (A : V ≃ₗ[K] W) : ℙ K V ≃ ℙ K W where
  toFun := Projectivization.map A.toLinearMap A.injective
  invFun := Projectivization.map A.symm.toLinearMap A.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h x hx =>
      simp only [Projectivization.map_mk,LinearEquiv.coe_coe]
      rw [mk_eq_mk_iff']
      exact ⟨1, by simp⟩
  right_inv p := by
    induction p using Projectivization.ind with
    | h x hx =>
      simp only [Projectivization.map_mk,LinearEquiv.coe_coe]
      rw [mk_eq_mk_iff']
      exact ⟨1, by simp⟩

theorem projective_fixed_basis [Finite V] {σ : K ≃+* K}
    {f : V →ₛₗ[σ.toRingHom] V} (hf : Function.Injective f)
    (hs : Submodule.span K (projectiveFixedReps hf) = ⊤) :
    ∃ (B : Module.Basis (Fin (Module.finrank K V)) K V)
      (eig : Fin (Module.finrank K V) → K),
      (∀ i, eig i ≠ 0) ∧ ∀ i, f (B i) = eig i • B i := by
  classical
  let S := projectiveFixedReps hf
  have hspan : ⊤ ≤ Submodule.span K S := hs.ge
  let ι := (linearIndepOn_empty K (id : V → V)).extend (Set.empty_subset S)
  let b₀ : Module.Basis ι K V := Module.Basis.ofSpan hspan
  let _ : Fintype ι := Fintype.ofFinite ι
  let reindex : ι ≃ Fin (Module.finrank K V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let B := b₀.reindex reindex
  have hb (i : Fin (Module.finrank K V)) : B i ∈ S := by
    exact Module.Basis.ofSpan_subset hspan ⟨reindex.symm i,by simp only [B,Module.Basis.reindex_apply,b₀]⟩
  have he (i : Fin (Module.finrank K V)) : ∃ a : K, f (B i) = a • B i := by
    obtain ⟨x,hx,heq⟩ := hb i
    have h : Projectivization.map f hf x = x := hx
    rw [← x.mk_rep,Projectivization.map_mk,mk_eq_mk_iff'] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,by rw [← heq,← ha]⟩
  choose eig heig using he
  refine ⟨B,eig,?_,heig⟩
  intro i hi
  exact B.ne_zero i (hf (by rw [heig i,hi,zero_smul,map_zero]))

/-- A spanning family of fixed projective points yields diagonal
semilinear coordinates and an actual conjugacy of the projective maps. -/
theorem projective_fixed_diagonal [Finite V] {σ : K ≃+* K}
    {f : V →ₛₗ[σ.toRingHom] V} (hf : Function.Injective f)
    (hs : Submodule.span K (projectiveFixedReps hf) = ⊤) :
    let d := Module.finrank K V
    ∃ (g : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K))
      (hg : Function.Injective g) (eig : Fin d → K),
      (∀ i, eig i ≠ 0) ∧ (∀ v i, g v i = eig i * σ (v i)) ∧
      ∃ e : ℙ K V ≃ ℙ K (Fin d → K), ∀ x,
        e (Projectivization.map f hf x) = Projectivization.map g hg (e x) := by
  classical
  dsimp only
  let d := Module.finrank K V
  obtain ⟨B,eig,heig_nonzero,heig⟩ := projective_fixed_basis hf hs
  let A : V ≃ₗ[K] (Fin d → K) := B.equivFun
  let g : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K) :=
    A.toLinearMap.comp (f.comp A.symm.toLinearMap)
  have hg : Function.Injective g := A.injective.comp (hf.comp A.symm.injective)
  have hcoord (v : Fin d → K) (i : Fin d) : g v i = eig i * σ (v i) := by
    have hx : A.symm v = ∑ j, v j • B j := B.equivFun_symm_apply v
    change A (f (A.symm v)) i = _
    rw [hx, map_sum, map_sum]
    simp only [Finset.sum_apply]
    simp_rw [f.map_smulₛₗ, heig, A.map_smul, Pi.smul_apply, smul_eq_mul]
    have hA (j : Fin d) : A (B j) i = if j=i then 1 else 0 := B.equivFun_self j i
    simp_rw [hA]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  refine ⟨g,hg,eig,heig_nonzero,hcoord,projectiveLinearEquiv A,?_⟩
  intro x
  induction x using Projectivization.ind with
  | h v hv =>
    simp only [projectiveLinearEquiv,Equiv.coe_fn_mk,Projectivization.map_mk,LinearEquiv.coe_coe]
    rw [mk_eq_mk_iff']
    refine ⟨1,?_⟩
    change 1 • A (f (A.symm (A v))) = A (f v)
    simp

end Coordinates

/-- The nontrivial-field-automorphism case of the projective fixed-point
bound, for an arbitrary injective semilinear transformation. -/
theorem semilinear_projective_bound {K : Type*} [Field K] [Finite K] {d : ℕ}
    (σ : K ≃+* K) {t : K} (ht : σ t ≠ t)
    (f : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K)) (hf : Function.Injective f) :
    2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K (Fin d → K))+1 := by
  by_cases hs : Submodule.span K (projectiveFixedReps hf) = ⊤
  · obtain ⟨g,hg,eig,heig_nonzero,hcoord,E,hE⟩ := projective_fixed_diagonal hf hs
    have h := diagonal_semilinear_projective_bound σ ht g hg eig heig_nonzero hcoord
    rwa [← fixedCount_conjugate E hE, ← Nat.card_congr E] at h
  · exact (projective_fixed_nonspanning hf hs).trans (Nat.le_succ _)

#print axioms projective_fixed_nonspanning
#print axioms projective_fixed_diagonal
#print axioms semilinear_projective_bound

end KiwiLean.Wave16_2
