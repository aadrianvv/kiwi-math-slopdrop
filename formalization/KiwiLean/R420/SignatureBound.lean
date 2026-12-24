module

public import KiwiLean.R420.Quadrature

public section

/-! # The signature bound on the central degree

All lower-degree evaluation columns form a totally isotropic subspace
perpendicular to every middle-degree evaluation. Adding these columns
to a nonpositive subspace in the signed middle degree gives a subspace
injecting into the coordinates with the opposite parity.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ} [Fintype (Facet Δ d)]
    (S : Shell Δ d) (P : Samples Δ θ) (interp : Interpolates Δ θ)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (t : PositiveTrace Δ θ tr)
local notation "F" => Facet Δ d
local notation "U" => linear Δ θ
local notation "A" => Canonical.Ring Δ θ
local notation "Q" => Canonical.project Δ θ
local notation "M" => MvPolynomial V ℝ

namespace Shell

@[expose] def below (m : ℕ) := Finset.univ.filter fun s : F => (S.R s).card < m

@[expose] def opposite (m : ℕ) :=
  Finset.univ.filter fun s : F => (-1:ℝ)^(S.R s).card ≠ (-1:ℝ)^m

@[expose] def lowSpace (m : ℕ) :=
  Submodule.span ℝ (Set.range fun s : S.below m => P.values (mon ℝ (S.R s.val)))

theorem low_rank : finrank ℝ (S.lowSpace P m) = (S.below m).card := by
  have indep := (S.eval_basis P).comp (fun s : S.below m => s.val) Subtype.val_injective
  exact (finrank_span_eq_card indep).trans (Fintype.card_coe _)

private theorem coordinate {f : Dual ℝ (F → ℝ)}
    (sign : ∀ s, 0 < (-1:ℝ)^(S.R s).card * f ((Pi.basisFun ℝ F) s))
    {a : F → ℝ} (zero : ∀ s ∈ S.opposite m, a s = 0)
    (le : (-1:ℝ)^m * f (a*a) ≤ 0) : a = 0 := by
  let term (s : F) := (-1:ℝ)^m * (a s * a s * f ((Pi.basisFun ℝ F) s))
  have pos (s : F) (ne : a s ≠ 0) : 0 < term s := by
    have eq : (-1:ℝ)^(S.R s).card = (-1:ℝ)^m := by
      by_contra n
      exact ne (zero _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))
    unfold term
    rw [mul_left_comm,← eq]
    exact mul_pos (mul_self_pos.mpr ne) (sign s)
  have nonneg (s : F) : 0 ≤ term s := by
    by_cases ne : a s = 0
    · simp [term,ne]
    exact (pos s ne).le
  have sum : ∑ s, term s ≤ 0 := by
    rw [← (Pi.basisFun ℝ F).sum_repr (a*a),map_sum,Finset.mul_sum] at le
    simp only [Pi.basisFun_repr,Pi.mul_apply,map_smul,smul_eq_mul] at le
    exact le
  funext s
  change a s = 0
  by_contra ne
  exact (Finset.sum_pos' (fun s _ => nonneg s) ⟨s,Finset.mem_univ _,pos s ne⟩).not_ge sum

omit [DecidableEq V] [Fintype F] in
private theorem choose_lift {E : Submodule ℝ A} (le : E ≤ U ^ m) :
    ∃ B : E →ₗ[ℝ] M, ∀ x : E, (B x).IsHomogeneous m ∧ Q (B x) = x.val := by
  let N := homogeneousSubmodule V ℝ m
  let g := (Q).toLinearMap.comp N.subtype
  have range : LinearMap.range g = U ^ m := by
    rw [LinearMap.range_comp,Submodule.range_subtype,component]
  let i : E →ₗ[ℝ] g.range := Submodule.inclusion (le.trans range.symm.le)
  obtain ⟨B,hB⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  exact ⟨N.subtype.comp (B.comp i),fun x => ⟨(mem_homogeneousSubmodule _ _).mp
    (B (i x)).property,congrArg Subtype.val (DFunLike.congr_fun hB (i x))⟩⟩

variable (dim : m+m=d) {f : Dual ℝ (Facet Δ d → ℝ)}
    (ev : ∀ k ≤ d, ∀ p : MvPolynomial V ℝ, p.IsHomogeneous k →
      f (P.values p) = tr (Canonical.project Δ θ p))
include dim ev t

private theorem perp {n : ℕ} (le : n ≤ m) {b : M} (hb : b.IsHomogeneous n)
    {y : F → ℝ} (hy : y ∈ S.lowSpace P m) : f (y * P.values b) = 0 := by
  induction hy using Submodule.span_induction with
  | zero => rw [zero_mul,map_zero]
  | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]
  | mem y hy =>
    obtain ⟨s,rfl⟩ := hy
    have lt := (Finset.mem_filter.mp s.property).2
    have h := (mon_degree (S.R s.val)).mul hb
    rw [← P.product,ev _ (by omega) _ h]
    apply t.1.low ((S.R s.val).card+n) (by omega)
    rw [← component]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr h,rfl⟩

private theorem isotropic {y : F → ℝ} (hy : y ∈ S.lowSpace P m) :
    ∀ x ∈ S.lowSpace P m, f (y * x) = 0 := by
  apply Submodule.span_induction
  · rintro _ ⟨s,rfl⟩
    exact S.perp P t dim ev (Finset.mem_filter.mp s.property).2.le (mon_degree _) hy
  · rw [mul_zero,map_zero]
  · intro x z _ _ a b
    rw [mul_add,map_add,a,b,zero_add]
  intro c x _ a
  rw [mul_smul_comm,map_smul,a,smul_zero]

private theorem inject {E : Submodule ℝ A} [Module.Finite ℝ E] (le : E ≤ U ^ m)
    (nonpos : ∀ a ∈ E, (-1:ℝ)^m * tr (a*a) ≤ 0)
    (sign : ∀ s, 0 < (-1:ℝ)^(S.R s).card * f ((Pi.basisFun ℝ F) s)) :
    (S.below m).card + finrank ℝ E ≤ (S.opposite m).card := by
  obtain ⟨B,hB⟩ := choose_lift le
  let L := S.lowSpace P m
  let J := S.opposite m
  let g : (L × E) →ₗ[ℝ] (J → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp (L.subtype.coprod (P.values.comp B))
  have inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨y,x⟩ zero
    obtain ⟨hx,eq⟩ := hB x
    have mul (q : M) (hq : q.IsHomogeneous m) :
        f (P.values (B x) * P.values q) = tr (x.val * Q q) := by
      rw [← P.product,ev _ dim.le _ (hx.mul hq),map_mul (Q),eq]
    have a := S.perp P t dim ev le_rfl hx y.property
    have c := S.isotropic P t dim ev y.property _ y.property
    have vanish : y.val + P.values (B x) = 0 := by
      apply S.coordinate sign (fun s hs => congrFun (LinearMap.mem_ker.mp zero) ⟨s,hs⟩)
      rw [add_mul,mul_add,mul_add,map_add,map_add,map_add,c,a,mul_comm (P.values _),a,
        mul _ hx,eq,zero_add,zero_add,zero_add]
      exact nonpos _ x.property
    have xz : x = 0 := by
      apply Subtype.ext
      apply t.1.separate dim (le x.property)
      intro b hb
      rw [← component] at hb
      obtain ⟨q,hq,rfl⟩ := hb
      change tr (x.val * Q q) = 0
      have qh := (mem_homogeneousSubmodule _ _).mp hq
      rw [← mul _ qh,eq_neg_of_add_eq_zero_right vanish,neg_mul,map_neg,
        S.perp P t dim ev le_rfl qh y.property,neg_zero]
    rw [xz,map_zero,map_zero,add_zero] at vanish
    exact Prod.ext (Subtype.ext vanish) xz
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at rank
  rwa [← S.low_rank P]

omit ev in
include interp in
theorem signature_bound (ordered : S.R = P.negative) {E : Submodule ℝ A} (le : E ≤ U ^ m)
    (nonpos : ∀ a ∈ E, (-1:ℝ)^m * tr (a*a) ≤ 0) :
    (S.below m).card + finrank ℝ E ≤ (S.opposite m).card := by
  let _ := Canonical.finite interp
  obtain ⟨f,h⟩ := P.quadrature S interp t
  apply S.inject P t dim h le nonpos
  rw [ordered]
  exact P.weight t f h

#print axioms signature_bound
end Shell
end KiwiLean.R420
