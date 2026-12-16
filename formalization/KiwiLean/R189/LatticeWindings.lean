module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import KiwiLean.R189.MatchedProjection
public import KiwiLean.R189.PrimitiveBasis
public import KiwiLean.R189.GaussianWindings

@[expose] public section

/-!
# R189: genuine lattice fibres in the all-windings identity

Project an actual discrete integer lattice along a nonzero lattice vector.
An integer shift along that vector puts each fibre lift into a bounded
slab. Comparing its Gaussian weight to that lift proves summability of
the projected mass. The primitive direction gives an integer coordinate
on every fibre, so the checked rank-one Tonelli calculation applies.

The winding coefficient is the literal relative index [L ∩ ℝv : ℤv].
The concluding theorem proves equation (9) of `PROOF.md`, with no
projected-lattice assumptions. Poisson summation and the subsequent
quantitative estimates are separate.
-/

namespace KiwiLean.R189.LatticeWindings

open MeasureTheory Submodule Filter Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.PrimitiveBasis
open KiwiLean.R189.GaussianWindings
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparison with an inverse even power away from the origin. -/
private theorem gaussian_le_inverse_even_power {a t : ℝ} (aPos : 0 < a) (tPos : 0 < t)
    (m : ℕ) :
    Real.exp (-a * t ^ 2) ≤ ((m.factorial : ℝ) / a ^ m) * t ^ (-((2 * m : ℕ) : ℤ)) := by
  have factPos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have scalarPos : 0 < a * t ^ 2 := mul_pos aPos (pow_pos tPos _)
  have expLower := Real.pow_div_factorial_le_exp (a * t ^ 2) scalarPos.le m
  calc
    _ = (Real.exp (a * t ^ 2))⁻¹ := by rw [← Real.exp_neg, neg_mul]
    _ ≤ ((a * t ^ 2) ^ m / (m.factorial : ℝ))⁻¹ :=
      inv_anti₀ (div_pos (pow_pos scalarPos _) factPos) expLower
    _ = _ := by
      rw [inv_div, mul_pow, ← pow_mul, zpow_neg, zpow_natCast]
      field_simp

/-- Translated Gaussians are summable on every discrete integer lattice
in finite dimension, also if the lattice does not span the ambient space.
One centre point is discarded for comparison to a summable inverse power. -/
theorem summable_shifted_gaussian [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (aPos : 0 < a) (centre : E) :
    Summable fun x : L => Real.exp (-a * ‖(x : E) - centre‖ ^ 2) := by
  let m := Module.finrank ℤ L + 1
  let r : ℤ := -((2 * m : ℕ) : ℤ)
  have exponent : r < -Module.finrank ℤ L := by dsimp [r, m]; omega
  have powers := ZLattice.summable_norm_sub_zpow L r exponent centre
  refine (powers.mul_left ((m.factorial : ℝ) / a ^ m)).of_norm_bounded_eventually ?_
  have hfinite : {x : L | (x : E) = centre}.Finite := by
    exact (Set.finite_singleton centre).preimage Subtype.val_injective.injOn
  filter_upwards [hfinite.compl_mem_cofinite] with x hx
  have distancePos : 0 < ‖(x : E) - centre‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact gaussian_le_inverse_even_power aPos distancePos m

/-- Pick one lift per projection, then subtract an integer multiple of u
so its longitudinal coefficient is in [0,1). -/
theorem exists_projection_section_in_slab {L : Submodule ℤ E} (u : L)
    (nonzero : (u : E) ≠ 0) :
    ∃ lift : project (u : E) L → L,
      (∀ p, transverse (u : E) (lift p : E) = (p : E)) ∧
        ∀ p, ‖(lift p : E)‖ ^ 2 ≤ ‖(p : E)‖ ^ 2 + ‖(u : E)‖ ^ 2 := by
  classical
  have representative (p : project (u : E) L) :
      ∃ x : L, transverse (u : E) (x : E) = (p : E) := by
    obtain ⟨x, hx, projected⟩ := mem_project.mp p.property
    exact ⟨⟨x, hx⟩, projected⟩
  choose x projected using representative
  let coeff (z : E) : ℝ := ⟪(u : E), z⟫_ℝ / ‖(u : E)‖ ^ 2
  let lift (p : project (u : E) L) := x p - ⌊coeff (x p : E)⌋ • u
  have normNonzero : ‖(u : E)‖ ≠ 0 := norm_ne_zero_iff.mpr nonzero
  have liftProj (p : project (u : E) L) :
      transverse (u : E) (lift p : E) = (p : E) := by
    change transverse (u : E) ((x p - ⌊coeff (x p : E)⌋ • u : L) : E) = _
    rw [Submodule.coe_sub, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ,
      transverse_sub_smul nonzero, projected]
  refine ⟨lift, liftProj, fun p => ?_⟩
  have reduced (p) : coeff (lift p : E) = Int.fract (coeff (x p : E)) := by
    change coeff ((x p - ⌊coeff (x p : E)⌋ • u : L) : E) = _
    rw [Submodule.coe_sub, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
    simp only [coeff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ normNonzero), Int.fract]
  have offsetEq :
      ⟪(u : E), (lift p : E)⟫_ℝ / ‖(u : E)‖ =
        coeff (lift p : E) * ‖(u : E)‖ := by
    dsimp [coeff]
    field_simp
  have offsetNonneg : 0 ≤ coeff (lift p : E) * ‖(u : E)‖ := by
    rw [reduced]
    exact mul_nonneg (Int.fract_nonneg _) (norm_nonneg _)
  have offsetUpper : coeff (lift p : E) * ‖(u : E)‖ ≤ ‖(u : E)‖ := by
    rw [reduced]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Int.fract_lt_one (coeff (x p : E))).le (norm_nonneg (u : E))
  have split := norm_sq_split nonzero (lift p : E) 0
  simp only [zero_smul, sub_zero, zero_mul] at split
  rw [split, liftProj, offsetEq]
  exact add_le_add_right ((sq_le_sq₀ offsetNonneg (norm_nonneg _)).mpr offsetUpper) _

/-- The actual projected Gaussian has summable mass. The bounded lift
injects projected points into L and loses only the fixed Gaussian
factor `exp (a * ‖u‖²)`. No estimate is assumed on the density of the image. -/
theorem summable_projected_gaussian [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (aPos : 0 < a)
    (u : L) (nonzero : (u : E) ≠ 0) :
    Summable fun p : project (u : E) L => Real.exp (-a * ‖(p : E)‖ ^ 2) := by
  obtain ⟨lift, projects, bounded⟩ := exists_projection_section_in_slab u nonzero
  have injective : Function.Injective lift := fun p q same => Subtype.ext
    ((projects p).symm.trans ((congrArg (fun z : L => transverse (u : E) (z : E)) same).trans
      (projects q)))
  have liftGaussian : Summable fun p => Real.exp (-a * ‖(lift p : E)‖ ^ 2) := by
    simpa only [Function.comp_def, sub_zero] using
      (summable_shifted_gaussian L aPos (0 : E)).comp_injective injective
  refine (liftGaussian.mul_left (Real.exp (a * ‖(u : E)‖ ^ 2))).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) fun p => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (bounded p) aPos.le]

/-- Each lattice point is a chosen lift of its projection plus a unique
integer multiple of u. Primitivity is used exactly to show the integer
coordinate exists: it is not needed for the bounded-lift argument. -/
noncomputable def fibreEquivalence {L : Submodule ℤ E} (u : L) (nonzero : (u : E) ≠ 0)
    (primitive : SaturatedLine L u) (lift : project (u : E) L → L)
    (projects : ∀ p, transverse (u : E) (lift p : E) = (p : E)) :
    (project (u : E) L × ℤ) ≃ L := by
  let encode (p : project (u : E) L × ℤ) : L := lift p.1 + p.2 • u
  have projectionOf (p : project (u : E) L) (m : ℤ) :
      transverse (u : E) (encode (p, m) : E) = (p : E) := by
    change transverse (u : E) ((lift p + m • u : L) : E) = _
    rw [Submodule.coe_add, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul,
      transverse_self nonzero, smul_zero, add_zero, projects]
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · rintro ⟨p, m⟩ ⟨q, n⟩ same
    have sameProjection : p = q := Subtype.ext ((projectionOf p m).symm.trans
      ((congrArg (fun z : L => transverse (u : E) (z : E)) same).trans (projectionOf q n)))
    subst q
    change lift p + m • u = lift p + n • u at same
    have sameAmbient : (m : ℝ) • (u : E) = (n : ℝ) • (u : E) := by
      simpa only [Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul] using
        congrArg (fun z : L => (z : E)) (add_left_cancel same)
    exact Prod.ext rfl (Int.cast_injective (smul_left_injective ℝ nonzero sameAmbient))
  · intro x
    let p : project (u : E) L :=
      ⟨transverse (u : E) (x : E), mem_project.mpr ⟨(x : E), x.property, rfl⟩⟩
    let d := x - lift p
    have projectsToZero : transverse (u : E) (d : E) = 0 := by
      change transverse (u : E) ((x - lift p : L) : E) = 0
      rw [Submodule.coe_sub, map_sub, projects]
      exact sub_self _
    have onRealLine : (d : E) ∈ span ℝ {(u : E)} := by
      rw [transverse_apply, sub_eq_zero] at projectsToZero
      exact mem_span_singleton.mpr ⟨_, projectsToZero.symm⟩
    obtain ⟨m, hm⟩ := mem_span_singleton.mp (primitive d onRealLine)
    refine ⟨(p, m), ?_⟩
    change lift p + m • u = x
    rw [hm, add_comm, sub_add_cancel]

theorem fibreEquivalence_apply {L : Submodule ℤ E} (u : L) (nonzero : (u : E) ≠ 0)
    (primitive : SaturatedLine L u) (lift : project (u : E) L → L)
    (projects : ∀ p, transverse (u : E) (lift p : E) = (p : E))
    (p : project (u : E) L) (m : ℤ) :
    fibreEquivalence u nonzero primitive lift projects (p, m) = lift p + m • u := rfl

/-- A positive rescaling of the normal leaves the transverse map unchanged. -/
theorem transverse_pos_smul {u : E} {c : ℝ} (pos : 0 < c) :
    transverse (c • u) = transverse u := by
  ext x
  rw [transverse_apply, transverse_apply, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg pos.le, smul_smul]
  congr 1
  field_simp [pos.ne']

/-- The signed unit-normal height is also unchanged by a positive rescaling. -/
theorem height_pos_smul {u : E} (nonzero : u ≠ 0) {c : ℝ} (pos : 0 < c) (x : E) :
    ⟪c • u, x⟫_ℝ / ‖c • u‖ = ⟪u, x⟫_ℝ / ‖u‖ := by
  rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg pos.le]
  field_simp [pos.ne', norm_ne_zero_iff.mpr nonzero]

/-- The Gaussian mass of a shifted discrete integer lattice. -/
noncomputable def shiftedGaussianMass (L : Submodule ℤ E) (a : ℝ) (centre : E) : ℝ :=
  ∑' x : L, Real.exp (-a * ‖(x : E) - centre‖ ^ 2)

/-- The all-windings integral (9) on actual lattice fibres, when the
nonzero winding vector is specified as k times its primitive generator.
No summability or decomposition assumption is made on the projection. -/
theorem integral_actual_lattice_fibres [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : L) (nonzero : (u : E) ≠ 0) (primitive : SaturatedLine L u)
    {k : ℕ} (kPos : 0 < k) {width : ℝ} (widthPos : 0 < width) :
    let v : E := (k : ℝ) • (u : E)
    let a : ℝ := Real.pi / width ^ 2
    IntervalIntegrable (fun τ => shiftedGaussianMass L a (τ • v)) volume
        (-(1 / 2) : ℝ) (1 / 2 : ℝ) ∧
      (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), shiftedGaussianMass L a (τ • v)) =
        shiftedGaussianMass (project v L) a 0 * (width * (k : ℝ) / ‖v‖) := by
  let v : E := (k : ℝ) • (u : E)
  let a : ℝ := Real.pi / width ^ 2
  change IntervalIntegrable (fun τ => shiftedGaussianMass L a (τ • v)) volume
        (-(1 / 2) : ℝ) (1 / 2 : ℝ) ∧
      (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), shiftedGaussianMass L a (τ • v)) =
        shiftedGaussianMass (project v L) a 0 * (width * (k : ℝ) / ‖v‖)
  have kRealPos : 0 < (k : ℝ) := Nat.cast_pos.mpr kPos
  have aPos : 0 < a := div_pos Real.pi_pos (pow_pos widthPos 2)
  have vNonzero : v ≠ 0 := smul_ne_zero kRealPos.ne' nonzero
  have normPositive : 0 < ‖v‖ := norm_pos_iff.mpr vNonzero
  have vLength : ‖v‖ = (k : ℝ) * ‖(u : E)‖ := by
    change ‖(k : ℝ) • (u : E)‖ = _
    rw [norm_smul, Real.norm_of_nonneg kRealPos.le]
  have spacing : ‖v‖ / (k : ℝ) = ‖(u : E)‖ := by
    rw [vLength]
    field_simp
  have transverseSame : transverse v = transverse (u : E) := transverse_pos_smul kRealPos
  have sameProjection : project v L = project (u : E) L := by simp only [project, transverseSame]

  -- Write every point as its chosen lift plus m times the primitive vector.
  obtain ⟨lift, projects, _⟩ := exists_projection_section_in_slab u nonzero
  let P := project (u : E) L
  let e := fibreEquivalence u nonzero primitive lift projects
  have liftInjective : Function.Injective lift := fun p q same => Subtype.ext
    ((projects p).symm.trans ((congrArg (fun z : L => transverse (u : E) (z : E)) same).trans
      (projects q)))
  let : Countable P := liftInjective.countable
  let offset (p : P) := ⟪(u : E), (lift p : E)⟫_ℝ / ‖(u : E)‖
  let weight (p : P) := Real.exp (-a * ‖(p : E)‖ ^ 2)
  have coordinate (p : P) (m : ℤ) : (e (p, m) : E) = (lift p : E) + (m : ℝ) • (u : E) := by
    change ((lift p + m • u : L) : E) = _
    rw [Submodule.coe_add, Submodule.coe_smul, Int.cast_smul_eq_zsmul ℝ]
  have onFibre (p : P) (m : ℤ) : transverse v (e (p, m) : E) = (p : E) := by
    rw [transverseSame, coordinate, map_add, map_smul, transverse_self nonzero,
      smul_zero, add_zero, projects]
  have normalHeight (p : P) (m : ℤ) :
      ⟪v, (e (p, m) : E)⟫_ℝ / ‖v‖ = offset p + (m : ℝ) * ‖(u : E)‖ := by
    change ⟪(k : ℝ) • (u : E), (e (p, m) : E)⟫_ℝ / ‖(k : ℝ) • (u : E)‖ = _
    rw [height_pos_smul nonzero kRealPos, coordinate, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, add_div]
    change offset p + (m : ℝ) * ‖(u : E)‖ ^ 2 / ‖(u : E)‖ = _
    field_simp [norm_ne_zero_iff.mpr nonzero]

  -- The product sum converges by reindexing the shifted ambient Gaussian.
  have grouped (τ : ℝ) : shiftedGaussianMass L a (τ • v) =
      ∑' p : P, weight p * longitudinalFibre width ‖v‖ k (offset p) τ := by
    let f (z : L) := Real.exp (-a * ‖(z : E) - τ • v‖ ^ 2)
    let pair (pm : P × ℤ) := f (e pm)
    have fSummable : Summable f := summable_shifted_gaussian L aPos (τ • v)
    have pairSummable : Summable pair := fSummable.comp_injective e.injective
    calc
      _ = ∑' pm : P × ℤ, pair pm := (e.tsum_eq f).symm
      _ = ∑' p : P, ∑' m : ℤ, pair (p, m) := pairSummable.tsum_prod
      _ = _ := by
        refine tsum_congr fun p => ?_
        rw [longitudinalFibre, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        change Real.exp (-a * ‖(e (p, m) : E) - τ • v‖ ^ 2) = _
        rw [gaussian_factor vNonzero, onFibre, normalHeight, spacing]

  have weightsSummable : Summable weight := summable_projected_gaussian L aPos u nonzero
  have analytic := integral_weighted_longitudinal_fibres widthPos normPositive kPos
    offset weight (fun _ => Real.exp_nonneg _) weightsSummable
  simp_rw [grouped]
  refine ⟨analytic.1, ?_⟩
  rw [sameProjection]
  simpa only [shiftedGaussianMass, sub_zero, weight] using analytic.2

/-- Every nonzero lattice vector is a positive integer multiple of a
primitive generator on its line. The real coefficients whose multiples
lie in L form a discrete subgroup of ℝ, hence a cyclic group. -/
theorem exists_positive_primitive_generator {L : Submodule ℤ E} [DiscreteTopology L]
    (v : L) (nonzero : (v : E) ≠ 0) :
    ∃ (u : L) (k : ℕ), (u : E) ≠ 0 ∧ SaturatedLine L u ∧
      0 < k ∧ (v : E) = (k : ℝ) • (u : E) := by
  let coefficients : AddSubgroup ℝ := {
    carrier := {t : ℝ | t • (v : E) ∈ L}
    zero_mem' := by simp
    add_mem' {x y} xMem yMem := by
      change (x + y) • (v : E) ∈ L
      rw [add_smul]
      exact L.add_mem xMem yMem
    neg_mem' {x} xMem := by
      change (-x) • (v : E) ∈ L
      rw [neg_smul]
      exact L.neg_mem xMem }
  let toL (t : coefficients) : L := ⟨(t : ℝ) • (v : E), t.property⟩
  have continuousToL : Continuous toL := by
    exact (continuous_subtype_val.smul continuous_const).subtype_mk _
  have toLInjective : Function.Injective toL := fun x y equal => Subtype.ext
    (smul_left_injective ℝ nonzero (congrArg (fun z : L => (z : E)) equal))
  have discrete : DiscreteTopology coefficients :=
    DiscreteTopology.of_continuous_injective continuousToL toLInjective
  let : IsAddCyclic coefficients := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr discrete
  obtain ⟨g, generated⟩ := IsAddCyclic.exists_generator (α := coefficients)
  let c : coefficients := if (g : ℝ) < 0 then -g else g
  have cNonnegative : 0 ≤ (c : ℝ) := by
    dsimp [c]
    split_ifs with h
    · change 0 ≤ -(g : ℝ)
      linarith
    · exact le_of_not_gt h
  have cGenerates (y : coefficients) : ∃ n : ℤ, n • c = y := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (generated y)
    by_cases h : (g : ℝ) < 0
    · refine ⟨-n, ?_⟩
      simpa only [c, ite_eq_left h, neg_zsmul, smul_neg, neg_neg] using hn
    · exact ⟨n, by simpa only [c, ite_eq_right h] using hn⟩
  let one : coefficients := ⟨1, by change (1 : ℝ) • (v : E) ∈ L; simp⟩
  obtain ⟨m, hm⟩ := cGenerates one
  have coeffOne : (m : ℝ) * (c : ℝ) = 1 := by
    simpa only [AddSubgroup.coe_zsmul, zsmul_eq_mul] using
      congrArg (fun t : coefficients => (t : ℝ)) hm
  have cNonzero : (c : ℝ) ≠ 0 := by
    intro equality
    rw [equality, mul_zero] at coeffOne
    exact zero_ne_one coeffOne
  have mPositive : 0 < m := by
    by_contra! h
    have nonpositive : (m : ℝ) * (c : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) cNonnegative
    linarith
  let k := m.toNat
  have kInt : (k : ℤ) = m := Int.toNat_of_nonneg mPositive.le
  have kPositive : 0 < k := by
    exact_mod_cast (show (0 : ℤ) < (k : ℤ) by rwa [kInt])
  let u := toL c
  have uValue : (u : E) = (c : ℝ) • (v : E) := rfl
  have sameLine : (v : E) = (k : ℝ) • (u : E) := by
    rw [uValue, smul_smul, ← Int.cast_natCast, kInt, coeffOne, one_smul]
  refine ⟨u, k, smul_ne_zero cNonzero nonzero, ?_, kPositive, sameLine⟩
  intro z onLine
  obtain ⟨r, hr⟩ := mem_span_singleton.mp onLine
  let y : coefficients :=
    ⟨r * (c : ℝ), by
      change (r * (c : ℝ)) • (v : E) ∈ L
      rw [mul_smul, ← uValue, hr]
      exact z.property⟩
  obtain ⟨j, hj⟩ := cGenerates y
  have yValue : (j : ℝ) * (c : ℝ) = r * (c : ℝ) := by
    simpa only [AddSubgroup.coe_zsmul, zsmul_eq_mul] using
      congrArg (fun t : coefficients => (t : ℝ)) hj
  refine mem_span_singleton.mpr ⟨j, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, uValue, smul_smul, yValue,
    mul_smul, ← uValue, hr]

/-- The source's literal index [L ∩ ℝv : ℤv]. -/
noncomputable def windingIndex (L : Submodule ℤ E) (v : E) : ℕ :=
  (AddSubgroup.zmultiples v).relIndex
    (L.toAddSubgroup ⊓ (span ℝ {v}).toAddSubgroup)

/-- For v = k u with u primitive, the source's literal index is k. This
uses the injective integer parametrization of the primitive real line. -/
theorem windingIndex_eq_of_primitive {L : Submodule ℤ E} (u : L)
    (nonzero : (u : E) ≠ 0) (primitive : SaturatedLine L u)
    {k : ℕ} (kPos : 0 < k) {v : E} (winding : v = (k : ℝ) • (u : E)) :
    windingIndex L v = k := by
  have intWinding : v = (k : ℤ) • (u : E) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    exact winding
  have sameLine : span ℝ {v} = span ℝ {(u : E)} := by
    rw [winding]
    exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr kPos.ne')) _
  have primitiveSubgroup :
      L.toAddSubgroup ⊓ (span ℝ {(u : E)}).toAddSubgroup = AddSubgroup.zmultiples (u : E) := by
    ext x
    constructor
    · rintro ⟨xMem, xLine⟩
      obtain ⟨m, hm⟩ := mem_span_singleton.mp (primitive ⟨x, xMem⟩ xLine)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, congrArg (fun z : L => (z : E)) hm⟩
    · intro hx
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      refine ⟨L.smul_mem m u.property, ?_⟩
      change m • (u : E) ∈ span ℝ {(u : E)}
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact smul_mem _ _ (mem_span_singleton_self _)
  let param := zmultiplesHom E (u : E)
  have parametrizationInjective : Function.Injective param := by
    intro m n same
    have sameReal : (m : ℝ) • (u : E) = (n : ℝ) • (u : E) := by
      simpa only [param, zmultiplesHom_apply, Int.cast_smul_eq_zsmul ℝ] using same
    exact Int.cast_injective (smul_left_injective ℝ nonzero sameReal)
  have indexUnderMap := AddSubgroup.relIndex_map_map_of_injective
    (AddSubgroup.zmultiples (k : ℤ)) (AddSubgroup.zmultiples (1 : ℤ)) parametrizationInjective
  change (AddSubgroup.zmultiples v).relIndex
    (L.toAddSubgroup ⊓ (span ℝ {v}).toAddSubgroup) = k
  rw [sameLine, primitiveSubgroup, intWinding]
  simp only [AddMonoidHom.map_zmultiples, param, zmultiplesHom_apply, one_zsmul] at indexUnderMap
  exact indexUnderMap.trans (by
    simp only [Int.zmultiples_one, AddSubgroup.relIndex_top_right, Int.index_zmultiples,
      Int.natAbs_natCast])

/-- R189, equation (9), for every nonzero vector of a lattice. The
coefficient is the literal relative index [L ∩ ℝv : ℤv]. Integrability
and the exact identity are both proved; no summability, periodization,
or projection hypotheses remain. -/
theorem all_windings_identity [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : L) (nonzero : (v : E) ≠ 0) {width : ℝ} (widthPos : 0 < width) :
    let a : ℝ := Real.pi / width ^ 2
    IntervalIntegrable (fun τ => shiftedGaussianMass L a (τ • (v : E))) volume
        (-(1 / 2) : ℝ) (1 / 2 : ℝ) ∧
      (windingIndex L (v : E) : ℝ) * shiftedGaussianMass (project (v : E) L) a 0 =
        (‖(v : E)‖ / width) * (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          shiftedGaussianMass L a (τ • (v : E))) := by
  obtain ⟨u, k, uNonzero, primitive, kPos, winding⟩ :=
    exists_positive_primitive_generator v nonzero
  have index := windingIndex_eq_of_primitive u uNonzero primitive kPos winding
  obtain ⟨integrable, identity⟩ :=
    integral_actual_lattice_fibres L u uNonzero primitive kPos widthPos
  let a := Real.pi / width ^ 2
  change IntervalIntegrable (fun τ => shiftedGaussianMass L a (τ • (v : E))) volume
        (-(1 / 2) : ℝ) (1 / 2 : ℝ) ∧
      (windingIndex L (v : E) : ℝ) * shiftedGaussianMass (project (v : E) L) a 0 =
        (‖(v : E)‖ / width) * (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
           shiftedGaussianMass L a (τ • (v : E)))
  refine ⟨?_, ?_⟩
  · rw [winding]
    exact integrable
  · rw [index, winding, identity]
    have normNonzero : ‖(k : ℝ) • (u : E)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (smul_ne_zero (Nat.cast_ne_zero.mpr kPos.ne') uNonzero)
    field_simp [widthPos.ne', normNonzero]
    ring

end KiwiLean.R189.LatticeWindings
