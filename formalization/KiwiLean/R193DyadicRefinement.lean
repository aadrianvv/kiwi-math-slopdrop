import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete slicing: actual dyadic residue refinement

The integer counting layer of §2, equation (5) of R193. We first factor
reduction modulo two through the quotient by doubles of an integral subgroup.
Then we normalize differences in a residue class and multiply the resulting
bounds over the dyadic levels. The successive-minima rank profile is a
separate input to the final product bound.
-/

open scoped BigOperators

namespace KiwiLean.R193Dyadic

abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Space (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- The standard lattice in coordinates, as an integer-linear map. -/
def realify : Grid n →ₗ[ℤ] Space n where
  toFun x i := x i
  map_add' x y := by
    funext i
    exact Int.cast_add _ _
  map_smul' c x := by
    funext i
    change ((c * x i : ℤ) : ℝ) = c • (x i : ℝ)
    rw [Int.cast_mul, zsmul_eq_mul]

/-- Coordinatewise residue of an actual lattice vector. -/
def residue (d : ℕ) (u : Grid n) : Fin n → ZMod d := fun i => u i

private def residueHom (d : ℕ) : Grid n →+ (Fin n → ZMod d) where
  toFun := residue d
  map_zero' := by funext i; exact Int.cast_zero
  map_add' u v := by funext i; exact Int.cast_add _ _

/-- All integral points of a real subspace, without selecting a lattice basis
for the real subspace itself. -/
def integralPoints (V : Submodule ℝ (Space n)) : Submodule ℤ (Grid n) :=
  (V.restrictScalars ℤ).comap realify

/-- An integral submodule basis in integer coordinates is still independent
after scalar extension to the reals. -/
theorem int_rank_le_real_dimension (V : Submodule ℝ (Space n)) :
    Module.finrank ℤ (integralPoints V) ≤ Module.finrank ℝ V := by
  let G := integralPoints V
  obtain ⟨s, b⟩ := G.basisOfPid (Pi.basisFun ℤ (Fin n))
  let v : Fin s → Grid n := fun i => (b i : Grid n)
  have hz : LinearIndependent ℤ v := b.linearIndependent.map' G.subtype G.ker_subtype
  have hr : LinearIndependent ℝ (fun i => realify (v i)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ)).mpr hz
  have hv : ∀ i, realify (v i) ∈ V := fun i => (b i).property
  have hf : Module.finrank ℤ G = s := by
    simpa using Module.finrank_eq_card_basis b
  rw [show integralPoints V = G from rfl, hf]
  have hinV : LinearIndependent ℝ (fun i => (⟨realify (v i), hv i⟩ : V)) :=
    hr.codRestrict V hv
  simpa using hinV.fintype_card_le_finrank

/-- The actual modulo-two residue image of finite lattice vectors in `V` has
at most `2^dim V` elements. The map factors through `G/2G` for the
integral submodule `G = V ∩ ℤⁿ`. Only the quotient size is needed. -/
theorem card_residues_two_le (P : Finset (Grid n)) (V : Submodule ℝ (Space n))
    (hP : ∀ x ∈ P, realify x ∈ V) :
    (P.image (residue 2)).card ≤ 2 ^ Module.finrank ℝ V := by
  classical
  let G := integralPoints V
  let ψ : G →ₗ[ℤ] (Fin n → ZMod 2) := (residueHom 2).toIntLinearMap.comp G.subtype
  let twice : Submodule ℤ G := LinearMap.range (LinearMap.lsmul ℤ G (2 : ℤ))
  have hk : twice ≤ ψ.ker := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
    funext i
    change (((2 : ℤ) * (u : Grid n) i : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  let q : ModN G 2 →ₗ[ℤ] (Fin n → ZMod 2) := twice.liftQ ψ hk
  let _ : Fintype (ModN G 2) := Fintype.ofFinite _
  have hsub : P.image (residue 2) ⊆ Finset.univ.image q := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    let uG : G := ⟨u, hP u hu⟩
    refine Finset.mem_image.mpr ⟨twice.mkQ uG, Finset.mem_univ _, ?_⟩
    exact twice.liftQ_apply ψ uG
  calc
    _ ≤ (Finset.univ.image q).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (ModN G 2) := by simpa using (Finset.card_image_le (s := Finset.univ) (f := q))
    _ = 2 ^ Module.finrank ℤ G := by rw [← Nat.card_eq_fintype_card, ModN.natCard_eq]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (int_rank_le_real_dimension V)

/-- Congruence means exact divisibility in every integer coordinate. -/
theorem residue_eq_iff_dvd {d : ℕ} {u v : Grid n} :
    residue d u = residue d v ↔ ∀ i, (d : ℤ) ∣ u i - v i := by
  constructor
  · intro h i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (v i) (u i) d).mp (congrFun h.symm i)
  · intro h
    funext i
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (v i) (u i) d).mpr (h i)).symm

/-- Subtract the chosen anchor and divide coordinatewise in `ℤ`. On the
anchor's residue class the division is exact. -/
def normalizedDifference (d : ℕ) (anchor u : Grid n) : Grid n :=
  fun i => (u i - anchor i) / (d : ℤ)

theorem normalizedDifference_spec {d : ℕ} {anchor u : Grid n}
    (hu : residue d u = residue d anchor) (i : Fin n) :
    (d : ℤ) * normalizedDifference d anchor u i = u i - anchor i :=
  Int.mul_ediv_cancel' ((residue_eq_iff_dvd.mp hu) i)

/-- Inside one mod-`d` class, the mod-`2d` classes are exactly the parity
classes of the normalized differences. -/
theorem double_residue_iff_normalized_parity {d : ℕ} (hd : 0 < d)
    {anchor u v : Grid n} (hu : residue d u = residue d anchor)
    (hv : residue d v = residue d anchor) :
    residue (2 * d) u = residue (2 * d) v ↔
      residue 2 (normalizedDifference d anchor u) = residue 2 (normalizedDifference d anchor v) := by
  simp only [residue_eq_iff_dvd, Nat.cast_ofNat]
  have hscale (i : Fin n) :
      u i - v i = (d : ℤ) *
        (normalizedDifference d anchor u i - normalizedDifference d anchor v i) := by
    rw [mul_sub, normalizedDifference_spec hu, normalizedDifference_spec hv]
    ring
  have hdbl : ((2 * d : ℕ) : ℤ) = (d : ℤ) * 2 := by push_cast; ring
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro hm i
    have hi := hm i
    rwa [hdbl, hscale i, mul_dvd_mul_iff_left hd0] at hi
  · intro hm i
    rw [hdbl, hscale i, mul_dvd_mul_iff_left hd0]
    exact hm i

private theorem card_image_le_of_equal_on_fibers {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] [Nonempty β]
    (P : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ u ∈ P, ∀ v ∈ P, g u = g v → f u = f v) :
    (P.image f).card ≤ (P.image g).card := by
  have hfac : Function.FactorsThrough (fun x : P => f x) (fun x : P => g x) :=
    fun {u v} huv => h u u.property v v.property huv
  obtain ⟨toF, hfun⟩ := (Function.factorsThrough_iff _).1 hfac
  have heq : P.image f = (P.image g).image toF := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x hx => congrFun hfun ⟨x, hx⟩)
  rw [heq]
  exact Finset.card_image_le

/-- One parent class has at most `2^dim V` refinements, where `V` contains
the entire collection of its normalized differences. -/
theorem card_refinements_in_class (P : Finset (Grid n)) {d : ℕ} (hd : 0 < d)
    (anchor : Grid n) (hSame : ∀ u ∈ P, residue d u = residue d anchor)
    (V : Submodule ℝ (Space n))
    (hV : ∀ u ∈ P, realify (normalizedDifference d anchor u) ∈ V) :
    (P.image (residue (2 * d))).card ≤ 2 ^ Module.finrank ℝ V := by
  let diffs := P.image (normalizedDifference d anchor)
  calc
    _ ≤ (P.image (fun u => residue 2 (normalizedDifference d anchor u))).card :=
      card_image_le_of_equal_on_fibers P _ _ (fun u hu v hv heq =>
        (double_residue_iff_normalized_parity hd (hSame u hu) (hSame v hv)).2 heq)
    _ = (diffs.image (residue 2)).card := by rw [Finset.image_image]; rfl
    _ ≤ _ := card_residues_two_le diffs V (fun w hw => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hV u hu)

/-- Reduction from fine residues to their parent residues. -/
def parentResidue (d : ℕ) (a : Fin n → ZMod (2 * d)) : Fin n → ZMod d :=
  fun i => ZMod.castHom (Nat.dvd_mul_left d 2) (ZMod d) (a i)

@[simp] theorem parentResidue_residue (d : ℕ) (u : Grid n) :
    parentResidue d (residue (2 * d) u) = residue d u := by
  funext i
  exact map_intCast (ZMod.castHom (Nat.dvd_mul_left d 2) (ZMod d)) (u i)

/-- The finite partition refinement from mod `d` to mod `2d`. The rank
factor is charged once per level, not once per lattice point. -/
theorem card_residues_double_le (P : Finset (Grid n)) {d : ℕ} (hd : 0 < d)
    (V : Submodule ℝ (Space n))
    (hV : ∀ a ∈ P, ∀ u ∈ P, residue d u = residue d a →
      realify (normalizedDifference d a u) ∈ V) :
    (P.image (residue (2 * d))).card ≤ (P.image (residue d)).card * 2 ^ Module.finrank ℝ V := by
  let fine := P.image (residue (2 * d))
  let coarse := P.image (residue d)
  have hMaps : Set.MapsTo (parentResidue (n := n) d)
      (fine : Set (Fin n → ZMod (2 * d))) (coarse : Set (Fin n → ZMod d)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (show z ∈ fine from hz)
    exact (parentResidue_residue d u).symm ▸ Finset.mem_image_of_mem (residue d) hu
  have hBound (a : Fin n → ZMod d) (ha : a ∈ coarse) :
      (fine.filter (fun z => parentResidue d z = a)).card ≤ 2 ^ Module.finrank ℝ V := by
    obtain ⟨anchor, haP, hLabel⟩ := Finset.mem_image.mp ha
    let fiber := P.filter (fun u => residue d u = a)
    have hFiber : fine.filter (fun z => parentResidue d z = a) =
        fiber.image (residue (2 * d)) := by
      ext z
      simp only [fine, fiber, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h⟩
        exact ⟨u, ⟨hu, (parentResidue_residue d u).symm.trans h⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, (parentResidue_residue d u).trans h⟩
    rw [hFiber]
    have hSame : ∀ u ∈ fiber, residue d u = residue d anchor := fun u hu =>
      (Finset.mem_filter.mp hu).2.trans hLabel.symm
    exact card_refinements_in_class fiber hd anchor hSame V (fun u hu =>
      hV anchor haP u (Finset.mem_filter.mp hu).1 (hSame u hu))
  calc
    fine.card = ∑ a ∈ coarse, (fine.filter (fun z => parentResidue d z = a)).card :=
      Finset.card_eq_sum_card_fiberwise hMaps
    _ ≤ ∑ _ ∈ coarse, 2 ^ Module.finrank ℝ V := Finset.sum_le_sum hBound
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

/-- Residues are injective on the finite set once the modulus exceeds all
coordinate differences. -/
theorem residue_injOn_of_diameter (P : Finset (Grid n)) {d : ℕ}
    (hP : ∀ u ∈ P, ∀ v ∈ P, ∀ i, |u i - v i| < (d : ℤ)) :
    Set.InjOn (residue d) (P : Set (Grid n)) := by
  intro u hu v hv h
  funext i
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd ((residue_eq_iff_dvd.mp h) i) (hP u hu v hv i))

/-- Every finite set of actual lattice vectors is separated at some finite
dyadic level, including the empty set and ambient dimension zero. -/
theorem exists_dyadic_separation (P : Finset (Grid n)) :
    ∃ L : ℕ, Set.InjOn (residue (2^L)) (P : Set (Grid n)) := by
  let A := (P ×ˢ P) ×ˢ (Finset.univ : Finset (Fin n))
  let diameter : ℕ := A.sup (fun p => (p.1.1 p.2 - p.1.2 p.2).natAbs)
  refine ⟨diameter, residue_injOn_of_diameter P ?_⟩
  intro u hu v hv i
  have hmem : ((u, v), i) ∈ A :=
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, Finset.mem_univ _⟩
  have hle : (u i - v i).natAbs ≤ diameter :=
    Finset.le_sup (f := fun p => (p.1.1 p.2 - p.1.2 p.2).natAbs) hmem
  have hlt : (u i - v i).natAbs < 2 ^ diameter := hle.trans_lt Nat.lt_two_pow_self
  rw [← Int.natCast_natAbs]
  exact_mod_cast hlt

/-- Summing the real dimensions of the normalized-difference spaces over the
levels gives the dyadic lattice-point bound. The only terminal requirement
is that the last dyadic modulus separate the given points. -/
theorem card_le_dyadic_rank_product (P : Finset (Grid n)) (L : ℕ)
    (V : ℕ → Submodule ℝ (Space n))
    (hV : ∀ ℓ < L, ∀ a ∈ P, ∀ u ∈ P, residue (2^ℓ) u = residue (2^ℓ) a →
      realify (normalizedDifference (2^ℓ) a u) ∈ V ℓ)
    (hsep : Set.InjOn (residue (2^L)) (P : Set (Grid n))) :
    P.card ≤ ∏ ℓ ∈ Finset.range L, 2 ^ Module.finrank ℝ (V ℓ) := by
  have hbound : ∀ k ≤ L, (P.image (residue (2^k))).card ≤
      ∏ ℓ ∈ Finset.range k, 2 ^ Module.finrank ℝ (V ℓ) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [pow_zero, Finset.prod_range_zero]
        exact Finset.card_le_one.mpr (fun x _ y _ => Subsingleton.elim x y)
    | succ k ih =>
        intro hk
        have hkl : k < L := hk
        rw [Nat.pow_succ', Finset.prod_range_succ]
        exact (card_residues_double_le P (by positivity) (V k) (hV k hkl)).trans
          (Nat.mul_le_mul_right _ (ih hkl.le))
  rw [← Finset.card_image_of_injOn hsep]
  exact hbound L le_rfl

open scoped Pointwise

/-- Over the reals the integer-normalized vector is exactly the scaled
difference, without any remainder. -/
theorem realify_normalizedDifference {d : ℕ} (hd : 0 < d) {anchor u : Grid n}
    (h : residue d u = residue d anchor) :
    realify (normalizedDifference d anchor u) = (d : ℝ)⁻¹ • (realify u - realify anchor) := by
  have hscale : (d : ℝ) • realify (normalizedDifference d anchor u) =
      realify u - realify anchor := by
    funext i
    change (d : ℝ) * (normalizedDifference d anchor u i : ℝ) = (u i : ℝ) - (anchor i : ℝ)
    exact_mod_cast normalizedDifference_spec h i
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← hscale, smul_smul, inv_mul_cancel₀ hd0, one_smul]

/-- Ambient coordinate congruence is the same as congruence in the actual
sublattice `V ∩ ℤⁿ` for two points of `V`. Dividing their difference
cannot leave the real subspace. -/
theorem residue_eq_iff_sublattice_multiple (V : Submodule ℝ (Space n))
    {d : ℕ} (hd : 0 < d) {anchor u : Grid n} (ha : realify anchor ∈ V) (hu : realify u ∈ V) :
    residue d u = residue d anchor ↔ ∃ z ∈ integralPoints V, (d : ℤ) • z = u - anchor := by
  constructor
  · intro h
    let z := normalizedDifference d anchor u
    have hz : realify z ∈ V := by
      rw [realify_normalizedDifference hd h]
      exact V.smul_mem _ (V.sub_mem hu ha)
    refine ⟨z, hz, ?_⟩
    funext i
    change (d : ℤ) • z i = u i - anchor i
    rw [zsmul_eq_mul]
    exact normalizedDifference_spec h i
  · rintro ⟨z, _, hz⟩
    apply residue_eq_iff_dvd.mpr
    intro i
    refine ⟨z i, ?_⟩
    have hi := congrFun hz i
    change (d : ℤ) • z i = u i - anchor i at hi
    rw [zsmul_eq_mul] at hi
    exact hi.symm

/-- Starting with two points of `2R • C`, the normalized difference lies in
`(4R / d) • C`. The point of `C` used for the witness is the midpoint
of the first unscaled point and the negative of the second. -/
theorem normalizedDifference_mem_scaled_body {C : Set (Space n)}
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) (R : ℝ) {d : ℕ} (hd : 0 < d)
    {anchor u : Grid n} (ha : realify anchor ∈ (2 * R) • C) (hu : realify u ∈ (2 * R) • C)
    (h : residue d u = residue d anchor) :
    realify (normalizedDifference d anchor u) ∈ (4 * R / (d : ℝ)) • C := by
  obtain ⟨a, haC, haEq⟩ := Set.mem_smul_set.mp ha
  obtain ⟨v, hvC, hvEq⟩ := Set.mem_smul_set.mp hu
  let w := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-a)
  have hw : w ∈ C := hC hvC (hSym a haC) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  refine Set.mem_smul_set.mpr ⟨w, hw, ?_⟩
  rw [realify_normalizedDifference hd h, ← hvEq, ← haEq]
  funext i
  simp only [w, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, div_eq_mul_inv]
  ring

/-- The actual real span of short vectors from the lattice in `W`. -/
def shortSpan (C : Set (Space n)) (W : Submodule ℝ (Space n)) (rho : ℝ) :
    Submodule ℝ (Space n) :=
  Submodule.span ℝ (realify '' {z : Grid n | realify z ∈ W ∧ realify z ∈ rho • C})

/-- The rank-profile part of (5), using the actual dilates and actual integer
vectors. No assumption of the successive-minima rank upper bound appears
until one estimates these explicit short-vector spans. -/
theorem exists_short_span_dyadic_count (C : Set (Space n))
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) (R : ℝ) (W : Submodule ℝ (Space n))
    (P : Finset (Grid n)) (hP : ∀ x ∈ P, realify x ∈ W ∧ realify x ∈ (2 * R) • C) :
    ∃ L : ℕ, P.card ≤
      ∏ ℓ ∈ Finset.range L, 2 ^ Module.finrank ℝ (shortSpan C W (4 * R / (2 : ℝ)^ℓ)) := by
  obtain ⟨L, hsep⟩ := exists_dyadic_separation P
  refine ⟨L, card_le_dyadic_rank_product P L
    (fun ℓ => shortSpan C W (4 * R / (2 : ℝ)^ℓ)) ?_ hsep⟩
  intro ℓ _ a ha u hu hres
  have hd : 0 < (2 : ℕ)^ℓ := by positivity
  have hW : realify (normalizedDifference (2^ℓ) a u) ∈ W := by
    rw [realify_normalizedDifference hd hres]
    exact W.smul_mem _ (W.sub_mem (hP u hu).1 (hP a ha).1)
  have hBody : realify (normalizedDifference (2^ℓ) a u) ∈ (4 * R / (2 : ℝ)^ℓ) • C := by
    simpa using normalizedDifference_mem_scaled_body hC hSym R hd (hP a ha).2 (hP u hu).2 hres
  exact Submodule.subset_span ⟨_, ⟨hW, hBody⟩, rfl⟩

open scoped Classical

private theorem dyadic_threshold_one_column (L : ℕ) (X a : ℝ) (ha : 0 < a) :
    (2 : ℝ)^((Finset.range L).filter (fun ℓ => a ≤ X / (2 : ℝ)^ℓ)).card ≤
      max 1 (2 * X / a) := by
  let levels := (Finset.range L).filter (fun ℓ => a ≤ X / (2 : ℝ)^ℓ)
  change (2 : ℝ)^levels.card ≤ _
  by_cases hlevels : levels.Nonempty
  · let m := levels.max' hlevels
    have hm : m ∈ levels := Finset.max'_mem levels hlevels
    have hcard : levels.card ≤ m + 1 := by
      have hsub : levels ⊆ Finset.range (m+1) := by
        intro ℓ hℓ
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' levels ℓ hℓ))
      simpa using Finset.card_le_card hsub
    have hthreshold : a ≤ X / (2 : ℝ)^m := (Finset.mem_filter.mp hm).2
    have hmul : a * (2 : ℝ)^m ≤ X := (le_div_iff₀ (by positivity)).mp hthreshold
    have hmax : (2 : ℝ)^(m+1) ≤ 2 * X / a := by
      apply (le_div_iff₀ ha).2
      calc
        (2 : ℝ)^(m+1) * a = 2 * (a * (2 : ℝ)^m) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hcard).trans (hmax.trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hlevels, Finset.card_empty, pow_zero]
    exact le_max_left _ _

/-- Rearrange the level-by-level threshold counts into one factor per
minimum. Taking the largest occupied level for each minimum gives the
factor without a floor or logarithm formalization. -/
theorem dyadic_threshold_product {ι : Type*} [Fintype ι] (L : ℕ) (X : ℝ)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ ℓ ∈ Finset.range L,
      (2 : ℝ)^((Finset.univ.filter (fun i => a i ≤ X / (2 : ℝ)^ℓ)).card)) ≤
      ∏ i, max 1 (2 * X / a i) := by
  let row (ℓ : ℕ) := Finset.univ.filter (fun i => a i ≤ X / (2 : ℝ)^ℓ)
  let column (i : ι) := (Finset.range L).filter (fun ℓ => a i ≤ X / (2 : ℝ)^ℓ)
  have hc : (∑ ℓ ∈ Finset.range L, (row ℓ).card) = ∑ i, (column i).card := by
    simp_rw [row, column, Finset.card_filter]
    exact Finset.sum_comm
  change (∏ ℓ ∈ Finset.range L, (2 : ℝ)^(row ℓ).card) ≤ _
  calc
    _ = ∏ i, (2 : ℝ)^(column i).card := by simp only [Finset.prod_pow_eq_pow_sum, hc]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
      dyadic_threshold_one_column L X (a i) (ha i))

/-- The first inequality of (5), using the explicit short-span rank profile
for the supplied positive minima. The normalized differences and all
branching and product bookkeeping are proved; the rank profile remains a
separate hypothesis about the ambient geometry. -/
theorem short_lattice_count_le_minima_product (C : Set (Space n))
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) (R : ℝ) (W : Submodule ℝ (Space n))
    (P : Finset (Grid n)) (hP : ∀ x ∈ P, realify x ∈ W ∧ realify x ∈ (2 * R) • C)
    {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (hRank : ∀ ℓ : ℕ, Module.finrank ℝ (shortSpan C W (4 * R / (2 : ℝ)^ℓ)) ≤
      (Finset.univ.filter (fun i => a i ≤ 4 * R / (2 : ℝ)^ℓ)).card) :
    (P.card : ℝ) ≤ ∏ i, max 1 (8 * R / a i) := by
  obtain ⟨L, h⟩ := exists_short_span_dyadic_count C hC hSym R W P hP
  calc
    _ ≤ ∏ ℓ ∈ Finset.range L, (2 : ℝ)^Module.finrank ℝ (shortSpan C W (4 * R / (2 : ℝ)^ℓ)) := by
      exact_mod_cast h
    _ ≤ ∏ ℓ ∈ Finset.range L,
        (2 : ℝ)^((Finset.univ.filter (fun i => a i ≤ 4 * R / (2 : ℝ)^ℓ)).card) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun ℓ _ => pow_le_pow_right₀ (by norm_num) (hRank ℓ))
    _ ≤ ∏ i, max 1 (2 * (4 * R) / a i) := dyadic_threshold_product L (4 * R) a ha
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [show (2 : ℝ) * (4 * R) = 8 * R by ring]

end KiwiLean.R193Dyadic
