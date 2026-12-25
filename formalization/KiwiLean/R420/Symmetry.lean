module

public import KiwiLean.R420.FaceSum

/-! # Symmetrizing the multiplication defect

Compare two representatives x p = ℓ q in the reduced face ring. Applying
the omitted-factor sum gives the hypothesis of the cancellation rule.
-/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [Fintype V] {d k : ℕ}
    {Δ : P26a.FaceRing.Complex V} {θ : Fin d → V → K}
    {l x : Canonical.Ring Δ θ} {F : Canonical.Ring Δ θ →ₗ[K] Canonical.Ring Δ θ}
    (f : Action (linear Δ θ) k l x F)
    (r : Regular (linear Δ θ ^ (k+1)) (l^2))
    (hl : l ∈ linear Δ θ) (hx : x ∈ linear Δ θ)
    (links : Links Δ θ k l)

local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "π" => Canonical.project Δ θ
local notation "v" => vertex Δ θ

theorem form_rep (u : A) (hu : u ∈ U) : ∃ a : V → K, π (form a) = u := by
  rw [← pow_one U,← component] at hu
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨a,rfl⟩ := form_exists ((mem_homogeneousSubmodule _ _).mp hp)
  exact ⟨a,rfl⟩

theorem project_deg {p : MvPolynomial V K} (hp : p.IsHomogeneous k) :
    π p ∈ U^k := by
  rw [← component]
  exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hp,rfl⟩

include f r hl hx in
theorem commute {c : A} (hc : c ∈ U^k) : F (l*c) = x*c := by
  have a : F (l*c) ∈ U^(k+1) := f.degree _ (up hl hc)
  have b := up hx hc
  exact congrArg Subtype.val
    (r.cancel (a:=⟨_,a⟩) (b:=⟨_,b⟩) (by
      change l * F (l*c) = l * (x*c)
      rw [f.rep _ (up hl hc),mul_left_comm]))

theorem euler {p : MvPolynomial V K} (hp : p.IsHomogeneous k) :
    ∑ i, v i * π (pderiv i p) = k • π p := by
  simp only [vertex,← map_mul,← map_sum,hp.sum_X_mul_pderiv,map_nsmul]

include f r hl hx in
theorem expand_left {q : MvPolynomial V K} (hq : q.IsHomogeneous (k+1))
    (b : V → K) (hb : π (form b) = l) :
    omitted F (form b * q) = x * π q + (k+1) • (x * π q) := by
  rw [omitted_form,hb,f.rep _ (project_deg hq),← mul_smul_comm,← euler hq,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [commute f r hl hx (project_deg hq.pderiv),mul_left_comm]

include f r hl hx links in
theorem sum_zero [DecidableEq V] (p : MvPolynomial V K) (hp : p.IsHomogeneous (k+1)) :
    ∑ i, defect x F (π (X i)) (π (pderiv i p)) = 0 := by
  obtain ⟨a,ha⟩ := form_rep x hx
  obtain ⟨b,hb⟩ := form_rep l hl
  have t := f.degree _ (project_deg hp)
  rw [← component] at t
  obtain ⟨q,hq,eq⟩ := t
  change π q = F (π p) at eq
  have pure := (mem_homogeneousSubmodule _ _).mp hq
  have z : π (form a * p - form b * q) = 0 := by
    rw [map_sub,map_mul,map_mul,ha,hb,eq,f.rep _ (project_deg hp),sub_self]
  have h := descends f links (by
    rw [show k+2 = 1+(k+1) by omega]
    exact ((form_hom _).mul hp).sub ((form_hom _).mul pure)) z
  rw [map_sub,sub_eq_zero,omitted_form,ha,expand_left f r hl hx pure b hb,eq] at h
  simp only [defect_apply,Finset.sum_sub_distrib,← Finset.mul_sum,← map_sum,sub_eq_zero]
  rw [show (∑ i, π (X i) * π (pderiv i p)) = (k+1) • π p from euler hp,
    map_nsmul,mul_smul_comm]
  exact add_left_cancel h

include f r hl hx links in
theorem exchange [CharZero K] [DecidableEq V]
    {tr : A →ₗ[K] K} (soc : Socle U d tr) (hd : d = k+2+(k+2))
    {t c : A} (ht : t ∈ U) (hc : c ∈ U^k) :
    t * F (x*c) = x * F (t*c) := by
  apply sub_eq_zero.mp
  rw [← defect_apply]
  obtain ⟨a,rfl⟩ := form_rep t ht
  rw [← component] at hc
  obtain ⟨p,hp,rfl⟩ := hc
  have pure := (mem_homogeneousSubmodule _ _).mp hp
  have one (y : V → K) : π (form y) ∈ U := by
    rw [← pow_one U]
    exact (project_deg (Δ:=Δ) (θ:=θ) (form_hom y))
  exact Balance.vanish π (defect x F) (sum_zero f r hl hx links)
    (fun y z _ h => swap f soc hd hx (one y) (one z) (project_deg h))
    soc (by omega) form_rep a p pure (degree f hx (one a) (project_deg pure))

#print axioms exchange
#print axioms sum_zero
end KiwiLean.R420.Natural
