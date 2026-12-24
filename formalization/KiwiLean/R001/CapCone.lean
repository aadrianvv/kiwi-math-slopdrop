import KiwiLean.R001.CapSigns
import KiwiLean.R001.Cone

/-! Positive generation by the exact-order cap residue formulas. -/

namespace KiwiLean.R001
open scoped BigOperators
open Finset
variable {N : ℕ} [NeZero N]
local notation "G" => (ZMod N)ˣ

private noncomputable def orbit (f : ZMod N → ℚ) : ZMod N → ℚ :=
  ∑ u : G, exactOrder (fun x ↦ f ((u : ZMod N) * x))

private theorem orbit_dft (f : ZMod N → ℚ) (a : ZMod N) :
    ZMod.dft (fun x ↦ (orbit f x : ℂ)) a =
      if IsUnit a then (N : ℂ) * (unitMass f : ℂ) else 0 := by
  classical
  have he : (fun x ↦ (orbit f x : ℂ)) =
      ∑ u : G, fun x ↦ ((exactOrder (fun y ↦ f ((u : ZMod N) * y)) x : ℚ) : ℂ) := by
    funext x
    simp [orbit, Finset.sum_apply]
  rw [he, map_sum, Finset.sum_apply]
  by_cases ha : IsUnit a
  · obtain ⟨v,rfl⟩ := ha
    rw [ite_eq_left v.isUnit, ← sum_primitiveDFT_eq_mass f]
    refine Fintype.sum_equiv (Equiv.inv G |>.trans (Equiv.mulRight v)) _ _ (fun u ↦ ?_)
    change ZMod.dft (fun x ↦ ((exactOrder (fun y ↦ f ((u : ZMod N) * y)) x : ℚ) : ℂ)) (v : ZMod N) =
      ZMod.dft (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) (↑(u⁻¹*v) : ZMod N)
    rw [dft_rational_exactOrder, dft_rational_exactOrder,
      ite_eq_left ((fullOrder_iff_unit _).mpr v.isUnit),
      ite_eq_left ((fullOrder_iff_unit _).mpr (u⁻¹*v).isUnit)]
    exact ZMod.dft_comp_unitMul (fun x ↦ (f x : ℂ)) u v
  · simp only [dft_rational_exactOrder, ite_eq_right (fun h ↦ ha ((fullOrder_iff_unit a).mp h)),
      ite_eq_right ha, sum_const_zero]

private theorem orbit_eq_smul (f g : ZMod N → ℚ) (c : ℚ)
    (h : unitMass f = c * unitMass g) : orbit f = c • orbit g := by
  have he : (fun x ↦ (orbit f x : ℂ)) = (c : ℂ) • (fun x ↦ (orbit g x : ℂ)) := by
    apply ZMod.dft.injective
    funext a
    rw [map_smul, Pi.smul_apply, smul_eq_mul, orbit_dft, orbit_dft, h, Rat.cast_mul]
    split <;> ring
  funext a
  apply Rat.cast_injective (α := ℂ)
  simpa only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul] using congrFun he a

/-- All projected cap generators of either sign and positive integer scale,
including all unit dilations. -/
def capGenerators (n : ℕ) : Set (ZMod N → ℚ) :=
  {v | ∃ (b : Bool) (U : ℕ) (u : G), 0 < U ∧ v =
    exactOrder (fun x ↦ (if b then minusCapResidue n U else plusCapResidue n U)
      ((u : ZMod N) * x))}

private theorem orbit_mem_cone (n : ℕ) (b : Bool) (U : ℕ) (hU : 0 < U) :
    NonnegGenerated (capGenerators n : Set (ZMod N → ℚ))
      (orbit (if b then minusCapResidue n U else plusCapResidue n U)) := by
  unfold orbit
  apply NonnegGenerated.sum
  intro u _
  exact .basic ⟨b,U,u,hU,rfl⟩

/-- Every rational exact-period component is produced by nonnegative cap
multiplicities; no signed subtraction of caps is required. -/
theorem capCone_exactOrder (n : ℕ) (hN : 2 ≤ N) (g : ZMod N → ℚ) :
    NonnegGenerated (capGenerators n) (exactOrder g) := by
  classical
  obtain ⟨U, hU, hsign⟩ := capMass_opposite (N := N) n hN
  have hspan : exactOrder g ∈ Submodule.span ℚ (capGenerators n) := by
    apply Submodule.span_mono _ (plusCapResidue_span n (by omega) g)
    rintro _ ⟨⟨j,u⟩,rfl⟩
    exact ⟨false,j.val+1,u,by omega,rfl⟩
  apply NonnegGenerated.of_span_of_negative_orbits (I := G) hspan
  rintro _ ⟨b,V,u,hV,rfl⟩
  let f : ZMod N → ℚ := if b then minusCapResidue n V else plusCapResidue n V
  refine ⟨univ, (fun t ↦ exactOrder (fun x ↦ f ((t : ZMod N) * x))), u,
    mem_univ _, rfl, (fun t _ ↦ ⟨b,V,t,hV,rfl⟩), ?_⟩
  change NonnegGenerated (capGenerators n) (-orbit f)
  let p : ZMod N → ℚ := plusCapResidue n U
  let m : ZMod N → ℚ := minusCapResidue n U
  change unitMass p * unitMass m < 0 at hsign
  have aux (a : ZMod N → ℚ) (ha : NonnegGenerated (capGenerators n) (orbit a))
      (hna : unitMass a ≠ 0) (hh : 0 ≤ (-unitMass f) / unitMass a) :
      NonnegGenerated (capGenerators n) (-orbit f) := by
    let c := (-unitMass f) / unitMass a
    have hc : unitMass f = (-c) * unitMass a := by
      dsimp [c]
      field_simp
    rw [orbit_eq_smul f a (-c) hc, neg_smul, neg_neg]
    exact ha.smul hh
  have hp : NonnegGenerated (capGenerators n) (orbit p) := orbit_mem_cone n false U hU
  have hm : NonnegGenerated (capGenerators n) (orbit m) := orbit_mem_cone n true U hU
  rcases mul_neg_iff.mp hsign with ⟨hp0,hm0⟩ | ⟨hp0,hm0⟩
  · by_cases hf : 0 ≤ -unitMass f
    · exact aux p hp hp0.ne' (div_nonneg hf hp0.le)
    · exact aux m hm hm0.ne (div_nonneg_of_nonpos (le_of_not_ge hf) hm0.le)
  · by_cases hf : 0 ≤ -unitMass f
    · exact aux m hm hm0.ne' (div_nonneg hf hm0.le)
    · exact aux p hp hp0.ne (div_nonneg_of_nonpos (le_of_not_ge hf) hp0.le)

/-- After one positive common scaling, the primitive-period component is
a finite combination with genuine nonnegative integer cap multiplicities. -/
theorem capCone_integral (n : ℕ) (hN : 2 ≤ N) (g : ZMod N → ℚ) :
    ∃ (D : ℕ) (l : List (ℕ × (ZMod N → ℚ))), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ capGenerators n) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum = (D : ℚ) • exactOrder g :=
  NonnegGenerated.exists_integral_certificate (capCone_exactOrder n hN g)

#print axioms capCone_integral
end KiwiLean.R001
