module

public import KiwiLean.R420.ShellBasis

public section

/-! # Exact evaluation of the degree functional

Interpolation on restriction monomials yields a quadrature formula
through the top degree. The formula is determined at each facet by
its squarefree monomial. The sign of its weight is therefore the
parity of the number of negative coordinates.
-/

noncomputable section
namespace KiwiLean.R420.Samples
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ} [Fintype (Facet Δ d)]
    (S : Shell Δ d) (P : Samples Δ θ) (interp : Interpolates Δ θ)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (t : PositiveTrace Δ θ tr)
local notation "F" => Facet Δ d
local notation "U" => linear Δ θ
local notation "Q" => Canonical.project Δ θ
local notation "M" => MvPolynomial V ℝ

omit [DecidableEq V] [Fintype F] in
theorem product (p q : M) : P.values (p*q) = P.values p * P.values q := by
  ext s
  exact map_mul (aeval (P.w s)) _ _

include interp t in
private theorem reconstruct (f : Dual ℝ (F → ℝ))
    (basis : ∀ s, f (P.values (mon ℝ (S.R s))) = tr (Q (mon ℝ (S.R s))))
    (k : ℕ) (le : k ≤ d) (p : M) (hp : p.IsHomogeneous k) :
    f (P.values p) = tr (Q p) := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    have lower (i) (hi : i < k) (b : M) (hb : b.IsHomogeneous i) :
        P.values b ∈ f.ker := by
      apply LinearMap.mem_ker.mpr
      rw [ih _ hi (hi.le.trans le) _ hb]
      apply t.1.low i (hi.trans_le le)
      rw [← component]
      exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hb,rfl⟩
    have mem : Q p ∈ U ^ k := by
      rw [← component]
      exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hp,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((S.span interp k) mem)
    let g (s : F) : M := if (S.R s).card = k then mon ℝ (S.R s) else 0
    let q := ∑ s, c s • g s
    have hq : q.IsHomogeneous k := by
      apply (mem_homogeneousSubmodule _ _).mp
      apply Submodule.sum_mem
      intro s _
      apply Submodule.smul_mem
      unfold g
      split
      · rename_i h
        rw [← h]
        exact (mem_homogeneousSubmodule _ _).mpr (mon_degree _)
      exact Submodule.zero_mem _
    have gen (s : F) : Q (g s) = S.gen θ k s := by
      unfold g Shell.gen
      split
      · rw [mon,map_prod]; rfl
      rw [map_zero]
    have eq : Q q = Q p := by
      unfold q
      simp only [map_sum,map_smul,gen,hc]
    have rel : p-q ∈ Δ.reduced θ := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Q (p-q) = 0
      rw [map_sub,eq,sub_self]
    have val := LinearMap.mem_ker.mp (P.reduce lower (hp.sub hq) rel)
    rw [map_sub,map_sub,sub_eq_zero] at val
    rw [val,← eq]
    unfold q
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro s _
    unfold g
    split
    · rw [basis]
    simp

include interp t S in
theorem quadrature : ∃ f : Dual ℝ (F → ℝ), ∀ k ≤ d, ∀ p : M,
    p.IsHomogeneous k → f (P.values p) = tr (Q p) := by
  obtain ⟨s,_⟩ := S.bottom
  let _ : Nonempty F := ⟨s⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (S.eval_basis P) (finrank_pi ℝ).symm
  let a := fun s => tr (Q (mon ℝ (S.R s)))
  refine ⟨b.constr ℝ a,reconstruct S P interp t _ ?_⟩
  intro i
  have eq : b i = P.values (mon ℝ (S.R i)) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (S.eval_basis P) _) i
  rw [← eq,Basis.constr_basis]

omit [DecidableEq V] [Fintype F] in
private theorem orientation (s : F) :
    0 < (-1:ℝ)^(P.negative s).card * ∏ i ∈ s.val, P.w s i := by
  have eq : (-1:ℝ)^(P.negative s).card =
      ∏ i ∈ s.val, if P.w s i < 0 then (-1:ℝ) else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  rw [eq,← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro i hi
  split
  · rename_i h
    rw [neg_one_mul]
    exact neg_pos.mpr h
  rename_i h
  rw [one_mul]
  exact (lt_or_gt_of_ne ((P.support _ _).mpr hi)).resolve_left h

include t in
omit [Fintype F] in
theorem weight (f : Dual ℝ (F → ℝ))
    (exact_eval : ∀ k ≤ d, ∀ p : M, p.IsHomogeneous k → f (P.values p) = tr (Q p))
    (s : F) :
    0 < (-1:ℝ)^(P.negative s).card * f ((Pi.basisFun ℝ F) s) := by
  classical
  let c := ∏ i ∈ s.val, P.w s i
  have eq : P.values (mon ℝ s.val) = c • (Pi.basisFun ℝ F) s := by
    ext u
    rw [Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,mon_apply]
    by_cases same : s = u
    · subst u; rw [Pi.single_eq_same,mul_one]
    have sub : ¬ s.val ⊆ u.val := fun h =>
      same (Subtype.ext (Finset.eq_of_subset_of_card_le h (u.property.2.trans s.property.2.symm).le))
    obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
    rw [Pi.single_eq_of_ne (Ne.symm same),
      Finset.prod_eq_zero hi (not_ne_iff.mp (mt (P.support u i).mp miss)),mul_zero]
  have e := exact_eval _ s.property.2.le _ (mon_degree s.val)
  rw [eq,map_smul,smul_eq_mul,mon,map_prod] at e
  have h : 0 < c * f ((Pi.basisFun ℝ F) s) := e.symm ▸ t.2 s
  have a := mul_pos (P.orientation s) h
  have ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (P.support s i).mpr hi
  apply pos_of_mul_pos_right _ (sq_nonneg c)
  rw [sq]
  exact a.trans_eq (by unfold c; ring)

#print axioms quadrature
#print axioms weight
end KiwiLean.R420.Samples
