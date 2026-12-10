module

public import KiwiLean.Wave16_2Core
public import Mathlib.Algebra.Field.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Fixed-point exclusions for the odd-boundary Jones alternatives. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Finset

/-- The number of fixed points of a map on a finite set. -/
noncomputable def fixedCount {α : Type*} (f : α → α) : ℕ := Nat.card {x // f x = x}

theorem fixedCount_conjugate {α β : Type*} {f : α → α} {g : β → β}
    (e : α ≃ β) (he : ∀ x, e (f x) = g (e x)) :
    fixedCount f = fixedCount g := by
  refine Nat.card_congr (e.subtypeEquiv ?_)
  intro x
  rw [← he x, e.injective.eq_iff]

theorem rev_fixedCount_even {n k : ℕ} (hkn : k ≤ n) (hke : Even k) :
    fixedCount (rev n k) = n-k := by
  have hfix (x : Fin n) : rev n k x = x ↔ k ≤ x.val := by
    rw [← Fin.val_inj, rev_val, min_eq_right hkn]
    obtain ⟨j,hj⟩ := hke
    split_ifs <;> omega
  let e : {x : Fin n // k ≤ x.val} ≃ Fin (n-k) :=
    { toFun := fun x => ⟨x.val.val-k, by have := x.val.isLt; have := x.property; omega⟩
      invFun := fun y => ⟨⟨k+y.val, by have := y.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun x => Subtype.ext (Fin.ext (by dsimp; have := x.property; omega))
      right_inv := fun y => Fin.ext (by dsimp; omega) }
  exact (Nat.card_congr ((Equiv.subtypeEquivRight hfix).trans e)).trans (Nat.card_fin _)

/-- On the odd boundary the short reversal fixes strictly more than the
projective threshold, with its exact count given by `n-k`. -/
theorem odd_boundary_rev_exceeds_projective_bound {n m k : ℕ}
    (hn : Odd n) (hk : Even k) (ht : m+k+1=n) (hkm : k<m) :
    n+3 ≤ 2*fixedCount (rev n k) := by
  rw [rev_fixedCount_even (by omega) hk]
  obtain ⟨_,hN⟩ := hn
  obtain ⟨_,hK⟩ := hk
  omega

/-- The original gcd and boundary arithmetic force the short reversal
to have even length. -/
theorem odd_boundary_short_even {n m k : ℕ} (hn : Odd n) (ht : m+k+1=n)
    (hc : Nat.Coprime (n-m) (n-k)) : Even k := by
  by_contra h
  obtain ⟨_, hn'⟩ := hn
  obtain ⟨_, hk'⟩ := Nat.not_even_iff_odd.mp h
  have ha : 2 ∣ n-m := ⟨(n-m)/2, by omega⟩
  have hb : 2 ∣ n-k := ⟨(n-k)/2, by omega⟩
  have hh := Nat.dvd_gcd ha hb
  rw [hc.gcd_eq_one] at hh
  omega

/-- An actual nonidentity affine permutation of a finite field has at most
one fixed point. -/
theorem affine_fixedCount_le_one {K : Type*} [Field K] [Finite K] {f : K → K}
    (a b : K) (he : ∀ x, f x = a*x+b) (hne : f ≠ id) : fixedCount f ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  constructor
  intro x y
  apply Subtype.ext
  have hx : a*x.val+b = x.val := (he _).symm.trans x.property
  have hy : a*y.val+b = y.val := (he _).symm.trans y.property
  by_cases ha : a = 1
  · have hb : b = 0 := by
      rw [ha, one_mul] at hx
      exact add_left_cancel (hx.trans (add_zero _).symm)
    exfalso
    apply hne
    funext z
    simp [he,ha,hb]
  · have heq : (a-1)*(x.val-y.val) = 0 := by linear_combination hx-hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr ha))

/-- A translate of the fixed field by a moved scalar is disjoint from it.
This proves the exact factor two without any finite-field classification. -/
theorem fixedScalar_card_at_most_half {K : Type*} [Field K] [Finite K]
    (σ : K ≃+* K) {t : K} (ht : σ t ≠ t) :
    2*Nat.card {x : K // σ x = x} ≤ Nat.card K := by
  let F := {x : K // σ x = x}
  let embed (p : Bool × F) : K := if p.1 then t+p.2.val else p.2.val
  have hinj : Function.Injective embed := by
    rintro ⟨p,x⟩ ⟨q,y⟩ he
    cases p <;> cases q
    · exact Prod.ext rfl (Subtype.ext he)
    · have h : x.val = t+y.val := he
      have hs : x.val = σ t+y.val := by
        simpa only [map_add,x.property,y.property] using congrArg σ h
      exact (ht (add_right_cancel (hs.symm.trans h))).elim
    · have h : t+x.val = y.val := he
      have hs : σ t+x.val = y.val := by
        simpa only [map_add,x.property,y.property] using congrArg σ h
      exact (ht (add_right_cancel (hs.trans h.symm))).elim
    · have h : t+x.val = t+y.val := he
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have h := Nat.card_le_card_of_injective embed hinj
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simpa only [Nat.card_prod,hB] using h

/-- A nonzero scalar-twisted fixed-coordinate equation admits at most as
many solutions as the automorphism's fixed field. -/
theorem scaledSolutions_card_le_fixed {K : Type*} [Field K] [Finite K]
    (σ : K ≃+* K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card {x : K // a*σ x = b*x} ≤ Nat.card {x : K // σ x = x} := by
  let F := {x : K // σ x = x}
  let S := {x : K // a*σ x = b*x}
  by_cases hy : ∃ y : S, y.val ≠ 0
  · obtain ⟨y,hy⟩ := hy
    have h (x : S) : σ x.val = (b/a)*x.val := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff ha).mpr
      exact (mul_comm _ _).trans x.property
    let q (x : S) : F := ⟨x.val/y.val, by
      rw [map_div₀,h x,h y,mul_div_mul_left _ _ (div_ne_zero hb ha)]⟩
    refine Nat.card_le_card_of_injective q ?_
    intro x z hxz
    apply Subtype.ext
    have he : x.val/y.val = z.val/y.val := congrArg Subtype.val hxz
    exact (div_left_inj' hy).mp he
  · have hzero (x : S) : x.val = 0 := not_ne_iff.mp fun hx => hy ⟨x,hx⟩
    have hS : Nat.card S ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun x y => Subtype.ext ((hzero x).trans (hzero y).symm)⟩
    have hF : 1 ≤ Nat.card F := by
      let : Nonempty F := ⟨⟨0, map_zero σ⟩⟩
      exact Nat.card_pos
    exact hS.trans hF

/-- Doubling a projective count over a proper fixed field leaves it below
the ambient count plus one. The constant term is handled separately. -/
theorem twice_geomSum_le_of_twice_le {q q₀ : ℕ} (h : 2*q₀ ≤ q) (d : ℕ) :
    2*(∑ i ∈ range d, q₀^i) ≤ (∑ i ∈ range d, q^i)+1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d =>
      have hpow : 2*q₀^(d+1) ≤ q^(d+1) := by
        rw [pow_succ', ← mul_assoc, pow_succ']
        exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
      rw [sum_range_succ (fun i => q₀^i) (d+1), sum_range_succ (fun i => q^i) (d+1), Nat.mul_add]
      omega

section JonesInterface

open scoped LinearAlgebra.Projectivization

/-- The affine alternative in the natural prime-degree action. -/
structure JonesAffineModel (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) where
  K : Type
  [field : Field K]
  [finite : Finite K]
  prime : n.Prime
  coords : Fin n ≃ K
  acts : ∀ g ∈ G, ∃ a b : K, a ≠ 0 ∧ ∀ x, coords (g x) = a*coords x+b

attribute [instance] JonesAffineModel.field JonesAffineModel.finite

/-- The projective alternative in its natural action on projective points.
The dual hyperplane action is represented by the action on the dual space. -/
structure JonesProjectiveModel (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) where
  K : Type
  [field : Field K]
  [finite : Finite K]
  d : ℕ
  d_ge_two : 2 ≤ d
  coords : Fin n ≃ ℙ K (Fin d → K)
  acts : ∀ g ∈ G, ∃ (σ : K ≃+* K)
    (f : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K)) (hf : Function.Injective f),
      ∀ x, coords (g x) = Projectivization.map f hf (coords x)

attribute [instance] JonesProjectiveModel.field JonesProjectiveModel.finite

/-- The consequence of Jones, Theorem 1.2(1), used by the proof.
Only degrees eleven and twenty-three occur in its exceptional full-cycle case. -/
def JonesFullCycleClassification : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))), MulAction.IsPreprimitive G (Fin n) →
    (∃ g ∈ G, g.IsCycleOn (Set.univ : Set (Fin n))) →
    alternatingGroup (Fin n) ≤ G ∨ Nonempty (JonesAffineModel n G) ∨
      Nonempty (JonesProjectiveModel n G) ∨ n = 11 ∨ n = 23

/-- The fixed-point inequality for an actual nonidentity semilinear
projective action. Kept distinct from the classification premise. -/
def ProjectiveFixedPointBound : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (d : ℕ), 2 ≤ d →
    ∀ (σ : K ≃+* K) (f : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K))
      (hf : Function.Injective f), Projectivization.map f hf ≠ id →
        2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K (Fin d → K))+1

theorem rev_ne_id_of_two_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (rev n k : Fin n → Fin n) ≠ id := by
  intro h
  let z : Fin n := ⟨0, by omega⟩
  have hz : (rev n k z).val = 0 := congrArg Fin.val (congrFun h z)
  rw [rev_val, min_eq_right hkn, show z.val = 0 from rfl, ite_eq_left (by omega)] at hz
  omega

private theorem nonidentity_of_conjugate {α β : Type*} {f : α → α} {g : β → β}
    (e : α ≃ β) (he : ∀ x, e (f x) = g (e x)) (hne : f ≠ id) : g ≠ id := by
  intro hg
  apply hne
  funext x
  apply e.injective
  simpa only [hg,id_eq] using he x

/-- In the actual odd boundary, the classification's affine and projective
alternatives are ruled out by the short reversal's exact fixed-point count. -/
theorem odd_boundary_contains_alt_or_exception
    (jones : JonesFullCycleClassification) (projectiveBound : ProjectiveFixedPointBound)
    {n m k : ℕ} (hn : Odd n) (hk : Even k) (hk₂ : 2 ≤ k) (ht : m+k+1=n) (hkm : k<m)
    (hprim : MulAction.IsPreprimitive (group n m k) (Fin n))
    (hcycle : ∃ g ∈ group n m k, g.IsCycleOn (Set.univ : Set (Fin n))) :
    alternatingGroup (Fin n) ≤ group n m k ∨ n = 11 ∨ n = 23 := by
  have hlarge := odd_boundary_rev_exceeds_projective_bound hn hk ht hkm
  have hne := rev_ne_id_of_two_le hk₂ (by omega : k ≤ n)
  rcases jones n _ hprim hcycle with hA | hAff | hProj | hException
  · exact Or.inl hA
  · obtain ⟨A⟩ := hAff
    obtain ⟨a,b,_,hab⟩ := A.acts _ (revK_mem n m k)
    have hconj : ∀ x, A.coords (rev n k x) = (fun y => a*y+b) (A.coords x) := hab
    have hsmall := affine_fixedCount_le_one a b (fun _ => rfl)
      (nonidentity_of_conjugate A.coords hconj hne)
    rw [← fixedCount_conjugate A.coords hconj] at hsmall
    omega
  · obtain ⟨P⟩ := hProj
    obtain ⟨σ,f,hf,hconj⟩ := P.acts _ (revK_mem n m k)
    have hsmall := projectiveBound P.K P.d P.d_ge_two σ f hf
      (nonidentity_of_conjugate P.coords hconj hne)
    have hcard : Nat.card (ℙ P.K (Fin P.d → P.K)) = n :=
      (Nat.card_congr P.coords.symm).trans (Nat.card_fin _)
    rw [← fixedCount_conjugate P.coords hconj, hcard] at hsmall
    omega
  · exact Or.inr hException

end JonesInterface

#print axioms odd_boundary_rev_exceeds_projective_bound
#print axioms affine_fixedCount_le_one
#print axioms fixedScalar_card_at_most_half
#print axioms scaledSolutions_card_le_fixed
#print axioms odd_boundary_contains_alt_or_exception

section DiagonalProjective

open scoped LinearAlgebra.Projectivization
open Projectivization

private theorem exists_last_normalized {K : Type*} [Field K] {d : ℕ}
    (p : ℙ K (Fin d → K)) :
    ∃ (j : Fin d) (v : {v : Fin d → K // v ≠ 0}), v.val j = 1 ∧
      (∀ i : Fin d, j < i → v.val i = 0) ∧ mk' K v = p := by
  classical
  let S : Finset (Fin d) := univ.filter (fun i => p.rep i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hs
    apply p.rep_nonzero
    funext i
    change p.rep i = 0
    by_contra hi
    exact hs ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.max' hS
  have hj : p.rep j ≠ 0 := (mem_filter.mp (max'_mem S hS)).2
  let w : Fin d → K := fun i => p.rep i / p.rep j
  have hjw : w j = 1 := div_self hj
  have hw : w ≠ 0 := by
    intro h
    have hh := congrFun h j
    change w j = 0 at hh
    exact one_ne_zero (hjw.symm.trans hh)
  refine ⟨j,⟨w,hw⟩,hjw,?_,?_⟩
  · intro i hi
    have hp0 : p.rep i = 0 := by
      by_contra hh
      exact (not_lt_of_ge (le_max' S i (mem_filter.mpr ⟨mem_univ _,hh⟩))) hi
    simp [w,hp0]
  · rw [mk'_eq_mk, ← mk_rep p]
    apply (mk_eq_mk_iff' K w p.rep hw p.rep_nonzero).mpr
    refine ⟨(p.rep j)⁻¹, ?_⟩
    funext i
    change (p.rep j)⁻¹ * p.rep i = p.rep i / p.rep j
    rw [div_eq_mul_inv,mul_comm]

/-- Sharp general threshold for a nontrivial field automorphism once the
semilinear map is expressed in a basis of fixed projective directions. -/
theorem diagonal_semilinear_projective_bound {K : Type*} [Field K] [Finite K] {d : ℕ}
    (σ : K ≃+* K) {t : K} (ht : σ t ≠ t)
    (f : (Fin d → K) →ₛₗ[σ.toRingHom] (Fin d → K)) (hf : Function.Injective f)
    (eig : Fin d → K) (heig : ∀ i, eig i ≠ 0)
    (hcoord : ∀ v i, f v i = eig i * σ (v i)) :
    2*fixedCount (Projectivization.map f hf) ≤ Nat.card (ℙ K (Fin d → K))+1 := by
  classical
  let F := {x : ℙ K (Fin d → K) // Projectivization.map f hf x = x}
  have hnrm (x : F) := exists_last_normalized x.val
  choose j v h1 hz hp using hnrm
  have hcoordFix (x : F) (i : Fin d) : eig i * σ ((v x).val i) = eig (j x) * (v x).val i := by
    have he : Projectivization.map f hf (mk K (v x).val (v x).2) =
        mk K (v x).val (v x).2 := by
      rw [← mk'_eq_mk, hp]
      exact x.2
    rw [map_mk, mk_eq_mk_iff'] at he
    obtain ⟨a,ha⟩ := he
    have hh (k : Fin d) : eig k * σ ((v x).val k) = a * (v x).val k := by
      rw [← hcoord]
      exact (congrFun ha k).symm
    have h : eig (j x) = a := by simpa only [h1 x,map_one,mul_one] using hh (j x)
    rw [h,hh i]
  let ix (a : Fin d) (i : Fin a.val) : Fin d := ⟨i.val, i.isLt.trans a.isLt⟩
  let D (a : Fin d) := ∀ i : Fin a.val, {z : K // eig (ix a i)*σ z = eig a*z}
  let code (x : F) : Σ a : Fin d, D a :=
    ⟨j x, fun i => ⟨(v x).val (ix (j x) i), hcoordFix x _⟩⟩
  let decode (z : Σ a : Fin d, D a) (i : Fin d) : K :=
    if hi : i.val < z.1.val then (z.2 ⟨i.val,hi⟩).val else
      if i = z.1 then 1 else 0
  have hdecode (x : F) : decode (code x) = (v x).val := by
    funext i
    change (if hi : i.val < (j x).val then (v x).val (ix (j x) ⟨i.val,hi⟩)
      else if i = j x then 1 else 0) = _
    split_ifs with hlt hej
    · rfl
    · exact (hej ▸ h1 x).symm
    · exact (hz x i (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hej))).symm
  have hinj : Function.Injective code := by
    intro x y h
    have hv : v x = v y := Subtype.ext (by
      trans decode (code x)
      · exact (hdecode x).symm
      rw [h, hdecode])
    exact Subtype.ext ((hp x).symm.trans ((congrArg (mk' K) hv).trans (hp y)))
  let q₀ := Nat.card {z : K // σ z = z}
  have hcard (a : Fin d) : Nat.card (D a) ≤ q₀^a.val := by
    rw [Nat.card_pi]
    have hh : ∀ i : Fin a.val, Nat.card {z : K // eig (ix a i)*σ z=eig a*z} ≤ q₀ := by
      intro i
      exact scaledSolutions_card_le_fixed σ (heig _) (heig _)
    exact (prod_le_prod (fun i _ => hh i)).trans_eq (by simp)
  have hcount : fixedCount (Projectivization.map f hf) ≤ ∑ i ∈ range d, q₀^i := by
    change Nat.card F ≤ _
    refine (Nat.card_le_card_of_injective code hinj).trans ?_
    rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum (fun a _ => hcard a)
  have he : Nat.card (ℙ K (Fin d → K)) = ∑ i ∈ range d, Nat.card K ^ i :=
    Projectivization.card_of_finrank K _ (by simp)
  rw [he]
  exact (Nat.mul_le_mul_left 2 hcount).trans
    (twice_geomSum_le_of_twice_le (fixedScalar_card_at_most_half σ ht) d)

end DiagonalProjective

#print axioms diagonal_semilinear_projective_bound

end KiwiLean.Wave16_2
