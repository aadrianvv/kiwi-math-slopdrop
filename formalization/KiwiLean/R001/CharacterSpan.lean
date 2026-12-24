import KiwiLean.R001.ExactOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Character decomposition for the exact-order cap span in R001. -/

namespace KiwiLean.R001

open scoped BigOperators
open Finset

variable {N : ℕ} [NeZero N]
local notation "G" => (ZMod N)ˣ

noncomputable def charProfile (χ : DirichletCharacter ℂ N) : G → ℂ :=
  fun a ↦ χ (a : ZMod N)

noncomputable def orbitMoment (χ : DirichletCharacter ℂ N) (f : G → ℂ) : ℂ :=
  ∑ a : G, charProfile χ a⁻¹ * f a

private theorem orbitMoment_mul (χ : DirichletCharacter ℂ N) (f : G → ℂ) (b : G) :
    (∑ a : G, charProfile χ a⁻¹ * f (a * b)) = orbitMoment χ f * charProfile χ b := by
  rw [orbitMoment, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun a ↦ ?_)
  change charProfile χ a⁻¹ * f (a * b) =
    (charProfile χ ((a * b)⁻¹) * f (a * b)) * charProfile χ b
  rw [mul_right_comm _ _ (charProfile χ b)]
  -- Grouping the character factors cancels the translating unit.
  simp only [charProfile, ← map_mul, ← Units.val_mul]
  congr 2
  apply congrArg (fun u : G ↦ (u : ZMod N))
  simp [mul_comm (b⁻¹) (a⁻¹), mul_assoc]

variable {ι : Type*}

private noncomputable def orbitSpace (F : ι → G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : ι × G ↦ fun x ↦ F p.1 (p.2 * x)))

private theorem charProfile_mem (F : ι → G → ℂ) (χ : DirichletCharacter ℂ N)
    (i : ι) (h : orbitMoment χ (F i) ≠ 0) : charProfile χ ∈ orbitSpace F := by
  have hsum : (∑ a : G, charProfile χ a⁻¹ • (fun x ↦ F i (a * x))) ∈ orbitSpace F := by
    exact Submodule.sum_mem _ (fun a _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(i,a), rfl⟩))
  have he : (∑ a : G, charProfile χ a⁻¹ • (fun x ↦ F i (a * x))) =
      orbitMoment χ (F i) • charProfile χ := by
    funext b
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using orbitMoment_mul χ (F i) b
  rw [he] at hsum
  simpa only [smul_smul, inv_mul_cancel₀ h, one_smul] using
    (orbitSpace F).smul_mem (orbitMoment χ (F i))⁻¹ hsum

private theorem unitCharOrthog (a b : G) :
    (∑ χ : DirichletCharacter ℂ N, charProfile χ a⁻¹ * charProfile χ b) =
      if a = b then (N.totient : ℂ) else 0 := by
  simp only [charProfile, ← map_mul, ← Units.val_mul]
  rw [DirichletCharacter.sum_characters_eq]
  have h : ((↑(a⁻¹ * b) : ZMod N) = 1) ↔ a = b := by
    rw [← Units.val_one, Units.val_inj, inv_mul_eq_one]
  simp only [h]

/-- A family whose orbit moments cover all character lines generates every function
on the primitive frequency indices by unit translations. -/
theorem orbitSpan_eq_top (F : ι → G → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, ∃ i, orbitMoment χ (F i) ≠ 0) :
    Submodule.span ℂ (Set.range (fun p : ι × G ↦ fun x ↦ F p.1 (p.2 * x))) = ⊤ := by
  change orbitSpace F = ⊤
  apply top_unique
  intro g _
  have hn : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  let H : G → ℂ := ∑ χ : DirichletCharacter ℂ N, orbitMoment χ g • charProfile χ
  have hm : H ∈ orbitSpace F := by
    apply Submodule.sum_mem
    intro χ _
    obtain ⟨i, hi⟩ := h χ
    exact (orbitSpace F).smul_mem _ (charProfile_mem F χ i hi)
  have he : H = (N.totient : ℂ) • g := by
    funext b
    simp only [H, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, orbitMoment, Finset.sum_mul]
    rw [sum_comm]
    have hterm (a : G) (χ : DirichletCharacter ℂ N) :
        charProfile χ a⁻¹ * g a * charProfile χ b =
          g a * (charProfile χ a⁻¹ * charProfile χ b) := by ac_rfl
    simp only [hterm, ← Finset.mul_sum, unitCharOrthog, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true, mul_comm (g b)]
  rw [he] at hm
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    (orbitSpace F).smul_mem (N.totient : ℂ)⁻¹ hm


/-- Complex coefficients do not enlarge the span on rational-valued functions.
A rational-linear functional sending `1` to `1) sends a complex linear
combination of rational vectors to a rational one. -/
theorem mem_rationalSpan_of_complex {X : Type*} (F : ι → X → ℚ) (g : X → ℚ)
    (hg : (fun x ↦ (g x : ℂ)) ∈
      Submodule.span ℂ (Set.range (fun i x ↦ (F i x : ℂ)))) :
    g ∈ Submodule.span ℚ (Set.range F) := by
  obtain ⟨r, hr⟩ := Module.exists_dual_forall_apply_eq_one
    ((linearIndepOn_singleton_iff (R := ℚ) (v := fun _ : Unit ↦ (1 : ℂ))).mpr one_ne_zero)
  have hr₁ : r 1 = 1 := hr () (Set.mem_singleton _)
  have hcast (q : ℚ) (z : ℂ) : r (z * (q : ℂ)) = q * r z := by
    rw [mul_comm]
    change r (q • z) = q * r z
    rw [map_smul, smul_eq_mul]
  let S := Submodule.span ℚ (Set.range F)
  have ih : ∀ c : ℂ, (fun x ↦ r (c * (g x : ℂ))) ∈ S := by
    refine Submodule.span_induction (p := fun v _ ↦
      ∀ c : ℂ, (fun x ↦ r (c * v x)) ∈ S) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩ c
      simp only [hcast, mul_comm _ (r c)]
      exact S.smul_mem (r c) (Submodule.subset_span ⟨i, rfl⟩)
    · intro c
      simpa only [Pi.zero_apply, mul_zero, map_zero] using (show (fun _ : X ↦ (0 : ℚ)) ∈ S from S.zero_mem)
    · intro v w _ _ hv hw c
      simp only [Pi.add_apply, mul_add, map_add, ← Pi.add_def]
      exact S.add_mem (hv c) (hw c)
    · intro a v _ hv c
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using hv (c * a)
  simpa only [hcast, hr₁, mul_one] using ih 1

/-- The discrete Fourier transform restricted to the primitive frequencies. -/
noncomputable def primitiveDFT : (ZMod N → ℂ) →ₗ[ℂ] G → ℂ where
  toFun f u := ZMod.dft f (u : ZMod N)
  map_add' f g := by funext u; simp
  map_smul' c f := by funext u; simp

private def supported (f : ZMod N → ℂ) : Prop :=
  ∀ k : ZMod N, ¬IsUnit k → ZMod.dft f k = 0

private theorem supported_cast_exactOrder (f : ZMod N → ℚ) :
    supported (fun x ↦ (↑(exactOrder f x) : ℂ)) := by
  intro k hk
  have hn := fun h ↦ hk ((fullOrder_iff_unit k).mp h)
  simp only [dft_rational_exactOrder, ite_eq_right hn]

private theorem primitiveDFT_inj_of_supported {f g : ZMod N → ℂ}
    (hf : supported f) (hg : supported g) (h : primitiveDFT f = primitiveDFT g) : f = g := by
  apply ZMod.dft.injective
  funext k
  by_cases hk : IsUnit k
  · obtain ⟨u, rfl⟩ := hk
    exact congrFun h u
  · rw [hf k hk, hg k hk]

/-- In R001 the generators are rational functions of the residue. Once every
primitive character moment is nonzero for at least one member of the family,
the projected unit translates span the entire rational exact-order image. -/
theorem exactOrder_mem_span_of_moments (F : ι → ZMod N → ℚ)
    (h : ∀ χ : DirichletCharacter ℂ N, ∃ i,
      orbitMoment χ (primitiveDFT (fun x ↦ (↑(exactOrder (F i) x) : ℂ))) ≠ 0)
    (g : ZMod N → ℚ) :
    exactOrder g ∈ Submodule.span ℚ
      (Set.range (fun p : ι × G ↦ exactOrder (fun x ↦ F p.1 ((p.2 : ZMod N) * x)))) := by
  let V (p : ι × G) : ZMod N → ℚ :=
    exactOrder (fun x ↦ F p.1 ((p.2 : ZMod N) * x))
  let C (p : ι × G) (x : ZMod N) : ℂ := V p x
  let S := Submodule.span ℂ (Set.range C)
  let A (i : ι) := primitiveDFT (fun x ↦ (↑(exactOrder (F i) x) : ℂ))
  have hs : S.map primitiveDFT = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    convert orbitSpan_eq_top A h using 2
    ext v
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      refine ⟨(i, u⁻¹), ?_⟩
      funext a
      change A i (u⁻¹ * a) = primitiveDFT (C (i, u)) a
      have ha : addOrderOf (a : ZMod N) = N := (fullOrder_iff_unit _).mpr a.isUnit
      have hua : addOrderOf (↑(u⁻¹ * a) : ZMod N) = N :=
        (fullOrder_iff_unit _).mpr (u⁻¹ * a).isUnit
      simp only [A, primitiveDFT, LinearMap.coe_mk, AddHom.coe_mk, C, V,
        dft_rational_exactOrder, ite_eq_left ha, ite_eq_left hua, Units.val_mul]
      exact (ZMod.dft_comp_unitMul (fun x ↦ (F i x : ℂ)) u a).symm
    · rintro ⟨⟨i, u⟩, rfl⟩
      refine ⟨(i, u⁻¹), ?_⟩
      funext a
      change primitiveDFT (C (i, u⁻¹)) a = A i (u * a)
      have ha : addOrderOf (a : ZMod N) = N := (fullOrder_iff_unit _).mpr a.isUnit
      have hua : addOrderOf (↑(u * a) : ZMod N) = N :=
        (fullOrder_iff_unit _).mpr (u * a).isUnit
      simp only [A, primitiveDFT, LinearMap.coe_mk, AddHom.coe_mk, C, V,
        dft_rational_exactOrder, ite_eq_left ha, ite_eq_left hua, Units.val_mul]
      simpa only [inv_inv] using ZMod.dft_comp_unitMul (fun x ↦ (F i x : ℂ)) u⁻¹ a
  let w (x : ZMod N) : ℂ := ((exactOrder g x : ℚ) : ℂ)
  have hw : primitiveDFT w ∈ S.map primitiveDFT := by rw [hs]; trivial
  obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hw
  have hvs : supported v := by
    refine Submodule.span_induction (p := fun v _ ↦ supported v) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      exact supported_cast_exactOrder _
    · intro k _
      simp
    · intro v w _ _ hv hw k hk
      simp only [map_add, Pi.add_apply, hv k hk, hw k hk, add_zero]
    · intro c v _ hv k hk
      simp only [map_smul, Pi.smul_apply, hv k hk, smul_zero]
  have hvw := primitiveDFT_inj_of_supported hvs (supported_cast_exactOrder g) he
  rw [hvw] at hv
  exact mem_rationalSpan_of_complex V (exactOrder g) hv

#print axioms orbitSpan_eq_top
#print axioms exactOrder_mem_span_of_moments

end KiwiLean.R001
