module

public import KiwiLean.R420.CircuitWallKernel
public import KiwiLean.R420.LocalToGlobal

/-! # Primitive signs on the unchanged vertex figures at a wall

One common facet normalizes the sign of a local trace. This avoids
using the wall support as a strictly convex test on the parent. Only
the support induced *on the unchanged link* must be its positive
support. No sign premise about exceptional or singular links enters.
-/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

theorem compare_on {A R : Type*} [CommRing A] [CommRing R] [Algebra ℝ A] [Algebra ℝ R]
    {U : Submodule ℝ A} {T : Submodule ℝ R} {π : A →ₐ[ℝ] R} {x : A}
    {tr : A →ₗ[ℝ] ℝ} {τ : R →ₗ[ℝ] ℝ} {e : ℕ} (h : Section.Slice U T π x)
    (soc : Socle T e τ) {q : A} (hq : q∈U^e) (pos : 0<tr (x*q)) (loc : 0<τ (π q)) :
    ∃ c : ℝ, 0<c ∧ ∀ a∈U^e, tr (x*a)=c*τ (π a) := by
  refine ⟨_,div_pos pos loc,fun a ha => ?_⟩
  let r := τ (π a)/τ (π q)
  have zero : π (a-r • q)=0 := by
    apply soc.top _ (h.project (Submodule.sub_mem _ ha (Submodule.smul_mem _ r hq)))
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ loc.ne',sub_self]
  have z := congrArg tr (h.ker _ zero)
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,map_zero,sub_eq_zero,smul_eq_mul] at z
  rw [z]
  unfold r
  ring

variable {V W : Type*} [Fintype V] [Fintype W] {d e i r : ℕ} {Δ : Complex V} {Γ : Complex W}
    {θ : Fin d → V→ℝ} {φ : Fin e → W→ℝ} {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}
    {τ : Canonical.Ring Γ φ →ₗ[ℝ] ℝ} {t : V→ℝ} {v : V}
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "T" => linear Γ φ
local notation "L" => Origin.descend Δ θ t

theorem square_grade (s : Finset V) : square Δ θ s ∈ U ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [square,Finset.prod_empty,Finset.card_empty]
    erw [pow_zero (linear Δ θ)]
    exact Submodule.one_le.mp le_rfl
  | @insert j s no ih =>
    rw [square,Finset.prod_insert no,Finset.card_insert_of_notMem no]
    erw [pow_succ' (linear Δ θ) s.card]
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self j)) ih

theorem offC_facet_link [DecidableEq V] (pos : PositiveTrace Δ θ tr) (loc : PositiveTrace Γ φ τ)
    (dim : i+i+r=e) (size : e+1=d)
    {π : A →ₐ[ℝ] Canonical.Ring Γ φ} (slice : Section.Slice U T π (vertex Δ θ v))
    (wall : π L = Origin.descend Γ φ 1)
    (F : Facet Δ d) (vF : v∈F.val) (G : Facet Γ e)
    (same : ∃ c : ℝ, 0<c ∧ π (square Δ θ (F.val.erase v))=c • square Γ φ G.val)
    (hr : PrimitiveSign Γ φ i r) :
    ∀ a∈U^i, L^(r+1)*a=0 → vertex Δ θ v * a≠0 →
       0<(-1:ℝ)^i * tr (vertex Δ θ v * (L^r*a*a)) := by
  classical
  let S := F.val.erase v
  obtain ⟨c,cp,eq⟩ := same
  have card : S.card=e := by
    have := Finset.card_erase_add_one vF
    have := F.property.2
    dsimp [S]
    omega
  have grade : square Δ θ S ∈ U^e := card ▸ square_grade S
  have globalPos : 0 < tr (vertex Δ θ v * square Δ θ S) := by
    have co : square Δ θ F.val = vertex Δ θ v * square Δ θ S := by
      conv_lhs => rw [← Finset.insert_erase vF,square,Finset.prod_insert (Finset.notMem_erase _ _)]
      rfl
    exact co ▸ pos.2 F
  have localPos : 0<τ (π (square Δ θ S)) := by
    rw [eq,map_smul,smul_eq_mul]
    exact mul_pos cp (loc.2 G)
  obtain ⟨b,bp,trace⟩ := compare_on slice loc.1 grade globalPos localPos
  intro a ha zero nz
  have pk : (Origin.descend Γ φ 1)^(r+1)* π a=0 := by
    rw [← wall,← map_pow,← map_mul,zero,map_zero]
  have val := hr _ loc _ (slice.project ha) pk (fun z => nz (slice.ker a z))
  have mem : L^r * a * a ∈ U^e := by
    rw [show e=r+i+i by omega,pow_add U,pow_add U]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul ((linear Δ θ).pow_mem_pow (Section.form_linear _) r) ha) ha
  rw [trace _ mem,map_mul π,map_mul π,map_pow π,wall,mul_left_comm]
  exact mul_pos bp val

#print axioms offC_facet_link
end KiwiLean.R420.Wall
