import KiwiLean.R193UpperCollision
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete slicing: the selected section is a lattice subspace

A real central section cut out by integer normals is spanned by integer
vectors. Work in the rational coordinates first, take a rational basis of
the kernel, clear its denominators, and compare the dimensions.
-/

open scoped BigOperators

namespace KiwiLean.R193SectionLattice

open R193UpperCollision (Grid Space realGrid centralSection LatticeSpanned evaluation
  mem_centralSection_iff finrank_centralSection)

abbrev RatSpace (n : ℕ) := Fin n → ℚ
variable {n : ℕ}

/-- The coordinatewise rational-to-real map. -/
noncomputable def rationalToReal : RatSpace n →ₗ[ℚ] Space n := Pi.algebraMap (Fin n) ℚ ℝ

/-- The actual standard integer vectors in rational coordinates. -/
def rationalGrid (u : Grid n) : RatSpace n := fun i => u i

@[simp] theorem rationalToReal_rationalGrid (u : Grid n) :
    rationalToReal (rationalGrid u) = realGrid u := by
  funext i
  exact Rat.cast_intCast (u i)

/-- The real span of all coordinatewise casts of vectors in `U`. -/
noncomputable def realExtension (U : Submodule ℚ (RatSpace n)) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (rationalToReal '' (U : Set (RatSpace n)))

theorem realExtension_span (A : Set (RatSpace n)) :
    realExtension (Submodule.span ℚ A) = Submodule.span ℝ (rationalToReal '' A) := by
  let V := Submodule.span ℝ (rationalToReal '' A)
  have hc : Submodule.span ℚ A ≤ (V.restrictScalars ℚ).comap rationalToReal := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hc hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

/-- A rational basis in rational coordinates stays linearly independent
over the reals, and its casts span the real extension. -/
theorem finrank_realExtension (U : Submodule ℚ (RatSpace n)) :
    Module.finrank ℝ (realExtension U) = Module.finrank ℚ U := by
  let B := Module.finBasis ℚ U
  let f (i : Fin (Module.finrank ℚ U)) : RatSpace n := B i
  have hfSpan : Submodule.span ℚ (Set.range f) = U := by
    have hRange : Set.range f = U.subtype '' Set.range B := Set.range_comp _ _
    rw [hRange, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hlin : LinearIndependent ℚ f := B.linearIndependent.map' U.subtype U.ker_subtype
  let _ : FaithfulSMul ℚ ℝ :=
    (faithfulSMul_iff_algebraMap_injective ℚ ℝ).mpr (algebraMap ℚ ℝ).injective
  have hlinReal : LinearIndependent ℝ (fun i => rationalToReal (f i)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).mpr hlin
  have heq : Submodule.span ℝ (Set.range (fun i => rationalToReal (f i))) = realExtension U := calc
    _ = realExtension (Submodule.span ℚ (Set.range f)) := by
      rw [realExtension_span, ← Set.range_comp]
      rfl
    _ = realExtension U := congrArg realExtension hfSpan
  exact (congrArg (fun V : Submodule ℝ (Space n) => Module.finrank ℝ V) heq.symm).trans
    ((finrank_span_eq_card hlinReal).trans (Fintype.card_fin _))

/-- Clear all denominators by a single positive integer, explicitly the
product of the coordinate denominators. -/
theorem exists_integral_multiple (x : RatSpace n) :
    ∃ q : ℕ, 0 < q ∧ ∃ z : Grid n, rationalGrid z = (q : ℚ) • x := by
  let q : ℕ := ∏ i, (x i).den
  let z : Grid n := fun i => (x i).num * ((q / (x i).den : ℕ) : ℤ)
  refine ⟨q, Finset.prod_pos (fun i _ => (x i).den_pos), z, ?_⟩
  funext i
  let d := (x i).den
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have hd : d ∣ q := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  have hm : ((q / d : ℕ) : ℚ) * (d : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hnum : ((x i).num : ℚ) = x i * (d : ℚ) :=
    (div_eq_iff hdQ).mp (Rat.num_div_den (x i))
  change (((x i).num * ((q / d : ℕ) : ℤ) : ℤ) : ℚ) = (q : ℚ) * x i
  rw [Int.cast_mul, Int.cast_natCast, hnum, ← hm]
  ring

/-- The same denominator clearing viewed in real coordinates. -/
theorem exists_real_integral_multiple (x : RatSpace n) :
    ∃ q : ℕ, 0 < q ∧ ∃ z : Grid n, realGrid z = (q : ℝ) • rationalToReal x := by
  obtain ⟨q, hq, z, hz⟩ := exists_integral_multiple x
  refine ⟨q, hq, z, ?_⟩
  funext i
  have hi := congrFun hz i
  change (z i : ℚ) = (q : ℚ) * x i at hi
  change (z i : ℝ) = (q : ℝ) * (x i : ℝ)
  exact_mod_cast hi

private def rationalEval (x : RatSpace n) : RatSpace n →ₗ[ℚ] ℚ where
  toFun := fun u => ∑ i, u i * x i
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_assoc, Finset.mul_sum]

/-- The rational dot product, with the same coordinate formula as the real
form defining the actual central section. -/
private def rationalDot : LinearMap.BilinForm ℚ (RatSpace n) where
  toFun := rationalEval
  map_add' x y := by
    apply LinearMap.ext
    intro u
    change (∑ i, u i * (x i + y i)) = (∑ i, u i * x i) + ∑ i, u i * y i
    exact by simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro u
    change (∑ i, u i * (c * x i)) = c * (∑ i, u i * x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem rationalDot_swap (x u : RatSpace n) : rationalDot x u = rationalDot u x := by
  change (∑ i, u i * x i) = ∑ i, x i * u i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem rationalDot_single (x : RatSpace n) (i : Fin n) :
    rationalDot x (Pi.single (M := fun _ : Fin n => ℚ) i 1) = x i := by
  change (∑ j, Pi.single (M := fun _ : Fin n => ℚ) i 1 j * x j) = x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem rationalDot_nondegenerate : (rationalDot (n := n)).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · intro x hx
    funext i
    exact (rationalDot_single x i).symm.trans (hx (Pi.single i 1))
  · intro x hx
    funext i
    exact ((rationalDot_single x i).symm.trans (rationalDot_swap x _)).trans (hx (Pi.single i 1))

private theorem evaluation_rationalToReal (x u : RatSpace n) :
    evaluation (rationalToReal x) (rationalToReal u) = (rationalDot x u : ℝ) := by
  change (∑ i, (u i : ℝ) * (x i : ℝ)) = ((∑ i, u i * x i : ℚ) : ℝ)
  norm_cast

/-- Rational orthogonality survives scalar extension: the cast vector
annihilates the real span of all the rational normals. -/
private theorem rationalOrthogonal_mem_centralSection (U : Submodule ℚ (RatSpace n))
    {x : RatSpace n} (hx : x ∈ rationalDot.orthogonal U) :
    rationalToReal x ∈ centralSection (realExtension U) := by
  rw [mem_centralSection_iff]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  change rationalToReal u ∈ (evaluation (rationalToReal x)).ker
  have hz : rationalDot u x = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hx u hu
  rw [LinearMap.mem_ker, evaluation_rationalToReal, rationalDot_swap x u, hz, Rat.cast_zero]

/-- The real central section of a rational subspace is lattice-generated.
Use the rational orthogonal kernel's finite basis, clear each vector's
denominators, and compare the rank of the resulting integer span with the
exact dimension of the real section. -/
theorem centralSection_realExtension_latticeSpanned (U : Submodule ℚ (RatSpace n)) :
    LatticeSpanned (centralSection (realExtension U)) := by
  classical
  let V := rationalDot.orthogonal U
  let H := centralSection (realExtension U)
  let B := Module.finBasis ℚ V
  let v (i : Fin (Module.finrank ℚ V)) : RatSpace n := B i
  have hlin : LinearIndependent ℚ v := B.linearIndependent.map' V.subtype V.ker_subtype
  let _ : FaithfulSMul ℚ ℝ :=
    (faithfulSMul_iff_algebraMap_injective ℚ ℝ).mpr (algebraMap ℚ ℝ).injective
  have hlinReal : LinearIndependent ℝ (fun i => rationalToReal (v i)) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).mpr hlin
  have hvH (i : Fin (Module.finrank ℚ V)) : rationalToReal (v i) ∈ H :=
    rationalOrthogonal_mem_centralSection U (B i).property
  have hCleared (i : Fin (Module.finrank ℚ V)) :
      ∃ q : ℕ, 0 < q ∧ ∃ z : Grid n, realGrid z = (q : ℝ) • rationalToReal (v i) :=
    exists_real_integral_multiple (v i)
  choose q hq z hz using hCleared
  let D := Finset.univ.image z
  let J := Submodule.span ℝ (realGrid '' (D : Set (Grid n)))
  have hzH (i : Fin (Module.finrank ℚ V)) : realGrid (z i) ∈ H := by
    rw [hz i]
    exact H.smul_mem _ (hvH i)
  have hJH : J ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show u ∈ D from hu)
    exact hzH i
  have hvJ (i : Fin (Module.finrank ℚ V)) : rationalToReal (v i) ∈ J := by
    have hzJ : realGrid (z i) ∈ J :=
      Submodule.subset_span ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ _), rfl⟩
    have hq0 : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
    have hh := J.smul_mem (q i : ℝ)⁻¹ hzJ
    rw [hz i, inv_smul_smul₀ hq0] at hh
    exact hh
  have hlinJ : LinearIndependent ℝ (fun i => (⟨rationalToReal (v i), hvJ i⟩ : J)) :=
    hlinReal.codRestrict J hvJ
  have hdimV : Module.finrank ℚ V = n - Module.finrank ℚ U := by
    change Module.finrank ℚ (rationalDot.orthogonal U) = _
    rw [LinearMap.BilinForm.finrank_orthogonal rationalDot_nondegenerate, Module.finrank_fin_fun]
  have hdimH : Module.finrank ℝ H = Module.finrank ℚ V := by
    change Module.finrank ℝ (centralSection (realExtension U)) = _
    rw [finrank_centralSection, finrank_realExtension, hdimV]
  have hdimJ : Module.finrank ℝ H ≤ Module.finrank ℝ J := by
    rw [hdimH]
    simpa only [Fintype.card_fin] using hlinJ.fintype_card_le_finrank
  exact ⟨D, (Submodule.eq_of_le_of_finrank_le hJH hdimJ).symm⟩

/-- The selected central section in R193 is a lattice subspace, not merely
a real subspace whose normal span is generated by lattice vectors. -/
theorem centralSection_latticeSpanned {W : Submodule ℝ (Space n)} (hW : LatticeSpanned W) :
    LatticeSpanned (centralSection W) := by
  obtain ⟨D, hD⟩ := hW
  let A := rationalGrid '' (D : Set (Grid n))
  let U := Submodule.span ℚ A
  have hext : realExtension U = W := calc
    _ = Submodule.span ℝ (rationalToReal '' (rationalGrid '' (D : Set (Grid n)))) :=
      realExtension_span A
    _ = W := by
      have hcomp : (⇑(rationalToReal (n := n)) ∘ rationalGrid) = realGrid :=
        funext rationalToReal_rationalGrid
      rw [← Set.image_comp, hcomp, ← hD]
  rw [← hext]
  exact centralSection_realExtension_latticeSpanned U

end KiwiLean.R193SectionLattice
