import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest dual normal and covering radius in R193, §3

The unit ball of the body gauge is the original closed symmetric body.
Use integral linear functionals so that dual restriction and its inverse
are explicit over the actual integer submodule, rather than chosen bases.
-/

open scoped Classical NNReal Pointwise
open Module

namespace KiwiLean.R193LargeVolume

universe u

section Algebra

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The actual integer-valued forms on the integral submodule. -/
def IntegralOn (L : Submodule ℤ E) (f : Dual ℝ E) : Prop :=
  ∀ x ∈ L, ∃ z : ℤ, f x = (z : ℝ)

/-- The dual form takes the value one on some genuine lattice vector. -/
def PrimitiveOn (L : Submodule ℤ E) (f : Dual ℝ E) : Prop :=
  ∃ v ∈ L, f v = 1

/-- `r` bounds the absolute evaluation on the body gauge's unit ball;
the homogeneous form also applies before rescaling a vector. -/
def WidthBound (p : Seminorm ℝ E) (f : Dual ℝ E) (r : ℝ) : Prop :=
  ∀ x, |f x| ≤ r * p x

/-- Every nonzero integral form has width at least `r`. -/
def WidthLower (p : Seminorm ℝ E) (L : Submodule ℤ E) (r : ℝ) : Prop :=
  ∀ f : Dual ℝ E, IntegralOn L f → f ≠ 0 → ∀ M : ℝ, WidthBound p f M → r ≤ M

/-- Norm-gauge version of covering the whole space by translated dilates. -/
def Covers (p : Seminorm ℝ E) (L : Submodule ℤ E) (r : ℝ) : Prop :=
  ∀ x : E, ∃ y ∈ L, p (x-y) ≤ r

private theorem map_zsmul_real (f : Dual ℝ E) (z : ℤ) (x : E) :
    f (z • x) = (z : ℝ) * f x := by
  rw [map_zsmul, zsmul_eq_mul]

/-- The image of the form on lattice vectors, viewed inside the integers. -/
def integerValues (L : Submodule ℤ E) (f : Dual ℝ E) : Ideal ℤ where
  carrier := {z | ∃ x ∈ L, f x = (z : ℝ)}
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩
    exact ⟨x+y, L.add_mem hx hy, by rw [map_add, hfx, hfy, Int.cast_add]⟩
  smul_mem' := by
    rintro a b ⟨x, hx, hfx⟩
    exact ⟨a • x, L.smul_mem a hx, by
      rw [map_zsmul_real, hfx, smul_eq_mul, Int.cast_mul]⟩

/-- A shortest nonzero integral functional takes value one. Otherwise
divide it by the nonunit generator of its integer image. -/
theorem primitive_of_shortest (p : Seminorm ℝ E) (L : Submodule ℤ E)
    (hSpan : Submodule.span ℝ (L : Set E) = ⊤) (u : Dual ℝ E) (hu : IntegralOn L u)
    (hu0 : u ≠ 0) {h : ℝ} (hh : 0 < h) (hU : WidthBound p u h) (hMin : WidthLower p L h) :
    PrimitiveOn L u := by
  let I := integerValues L u
  let d := Submodule.IsPrincipal.generator I
  have hd0 : d ≠ 0 := by
    intro hd
    apply hu0
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hSpan]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z, hz⟩ := hu x hx
    have hzI : z ∈ I := ⟨x, hx, hz⟩
    have hdz : d ∣ z := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hzI
    rw [hd, zero_dvd_iff] at hdz
    change u x = 0
    simp [hz, hdz]
  by_cases hUnit : IsUnit d
  · have hOne : (1 : ℤ) ∈ I :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr (isUnit_iff_dvd_one.mp hUnit)
    obtain ⟨v, hv, hv1⟩ := hOne
    exact ⟨v, hv, by simpa using hv1⟩
  · have hdabs : (1 : ℤ) < |d| := by
      have hNe : |d| ≠ 1 := fun hEq => hUnit (Int.isUnit_iff_abs_eq.mpr hEq)
      have hPos : 0 < |d| := abs_pos.mpr hd0
      omega
    have hdabsReal : (1 : ℝ) < |(d : ℝ)| := by exact_mod_cast hdabs
    let f := (d : ℝ)⁻¹ • u
    have hfI : IntegralOn L f := by
      intro x hx
      obtain ⟨z, hz⟩ := hu x hx
      have hdz : d ∣ z := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp ⟨x, hx, hz⟩
      obtain ⟨b, hb⟩ := hdz
      refine ⟨b, ?_⟩
      have hd0R : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      change (d : ℝ)⁻¹ * u x = (b : ℝ)
      rw [hz, hb, Int.cast_mul, ← mul_assoc, inv_mul_cancel₀ hd0R, one_mul]
    have hf0 : f ≠ 0 := smul_ne_zero (inv_ne_zero (by exact_mod_cast hd0)) hu0
    have hfW : WidthBound p f (|(d : ℝ)|⁻¹ * h) := by
      intro x
      change |(d : ℝ)⁻¹ * u x| ≤ (|(d : ℝ)|⁻¹ * h) * p x
      rw [abs_mul, abs_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hU x) (by positivity)
    have hInv : |(d : ℝ)|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdabsReal
    linarith [hMin f hfI hf0 _ hfW, mul_lt_mul_of_pos_right hInv hh]

/-- The actual intersection lattice, viewed in the subtype of the kernel. -/
def sectionLattice (L : Submodule ℤ E) (u : Dual ℝ E) : Submodule ℤ u.ker :=
  L.comap (u.ker.subtype.restrictScalars ℤ)

private theorem sub_smul_mem_kernel (u : Dual ℝ E) {v : E} (hv : u v = 1) (x : E) :
    x - u x • v ∈ u.ker := by
  change u (x - u x • v) = 0
  rw [map_sub, map_smul, smul_eq_mul, hv, mul_one, sub_self]

/-- Projection to the kernel along a vector on the first integral level. -/
def kernelProjection (u : Dual ℝ E) (v : E) (hv : u v = 1) : E →ₗ[ℝ] u.ker :=
  (LinearMap.id - u.smulRight v).codRestrict u.ker (sub_smul_mem_kernel u hv)

@[simp] theorem kernelProjection_apply_coe (u : Dual ℝ E) (v : E) (hv : u v = 1) (x : E) :
    (kernelProjection u v hv x : E) = x-u x • v := rfl

@[simp] theorem kernelProjection_on_kernel (u : Dual ℝ E) (v : E) (hv : u v = 1) (x : u.ker) :
    kernelProjection u v hv (x : E) = x := by
  apply Subtype.ext
  have hx : u (x : E) = 0 := x.property
  simp [hx]

@[simp] theorem kernelProjection_on_split (u : Dual ℝ E) (v : E) (hv : u v = 1) :
    kernelProjection u v hv v = 0 := by
  apply Subtype.ext
  simp [hv]

theorem kernelProjection_mem_sectionLattice (L : Submodule ℤ E) (u : Dual ℝ E)
    (hu : IntegralOn L u) {v : E} (hv : v ∈ L) (hv1 : u v = 1) {x : E} (hx : x ∈ L) :
    kernelProjection u v hv1 x ∈ sectionLattice L u := by
  obtain ⟨z, hz⟩ := hu x hx
  change x - u x • v ∈ L
  rw [hz, Int.cast_smul_eq_zsmul]
  exact L.sub_mem hx (L.smul_mem z hv)

/-- The split projection gives an actual integral extension from the
section lattice. Its norm need not be minimal. -/
theorem exists_integral_extension (L : Submodule ℤ E) (u : Dual ℝ E)
    (hu : IntegralOn L u) (hSplit : PrimitiveOn L u) (w : Dual ℝ u.ker)
    (hw : IntegralOn (sectionLattice L u) w) :
    ∃ z : Dual ℝ E, IntegralOn L z ∧ z.domRestrict u.ker = w := by
  obtain ⟨v, hv, hv1⟩ := hSplit
  refine ⟨w.comp (kernelProjection u v hv1), ?_, ?_⟩
  · intro x hx
    exact hw _ (kernelProjection_mem_sectionLattice L u hu hv hv1 hx)
  · ext x
    simp only [LinearMap.domRestrict_apply, LinearMap.comp_apply, kernelProjection_on_kernel]

private theorem difference_of_extensions (u : Dual ℝ E) {v : E} (hv : u v = 1)
    (z g : Dual ℝ E) (h : g.domRestrict u.ker = z.domRestrict u.ker) :
    g = z + (g v - z v) • u := by
  ext x
  have hAt : g (x-u x • v) = z (x-u x • v) :=
    DFunLike.congr_fun h ⟨_, sub_smul_mem_kernel u hv x⟩
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hAt
  change g x = z x + (g v-z v) * u x
  nlinarith

private theorem integral_add_integer_multiple {L : Submodule ℤ E} {u z : Dual ℝ E}
    (hu : IntegralOn L u) (hz : IntegralOn L z) (q : ℤ) :
    IntegralOn L (z + (q : ℝ) • u) := by
  intro x hx
  obtain ⟨a, ha⟩ := hz x hx
  obtain ⟨b, hb⟩ := hu x hx
  refine ⟨a+q*b, ?_⟩
  change z x + (q : ℝ) * u x = ((a+q*b : ℤ) : ℝ)
  rw [ha, hb, Int.cast_add, Int.cast_mul]

/-- Exact half-width loss (6): lift integrally once, extend with the true
restricted norm by Hahn–Banach, then round only the difference along
the original normal. -/
theorem half_width_lower_on_section (p : Seminorm ℝ E) (L : Submodule ℤ E)
    (u : Dual ℝ E) (hu : IntegralOn L u) (hSplit : PrimitiveOn L u)
    {h : ℝ} (hU : WidthBound p u h) (hMin : WidthLower p L h) :
    WidthLower (p.comp u.ker.subtype) (sectionLattice L u) (h/2) := by
  intro w hwI hw0 M hwW
  obtain ⟨v, hv, hv1⟩ := hSplit
  obtain ⟨z, hzI, hzRes⟩ := exists_integral_extension L u hu ⟨v, hv, hv1⟩ w hwI
  have hM : 0 ≤ M := by
    by_contra! hNeg
    apply hw0
    ext x
    have hx := hwW x
    have hprod : M * (p.comp u.ker.subtype) x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hNeg.le (apply_nonneg _ _)
    exact abs_nonpos_iff.mp (hx.trans hprod)
  let s : ℝ≥0 := ⟨M, hM⟩
  have hDom (x : u.ker) : w x ≤ (s • p) (x : E) :=
    (le_abs_self _).trans (hwW x)
  obtain ⟨g, hgRes, hgW⟩ := w.exists_extension_of_le_seminorm_real u.ker hDom
  have hgRes' : g.domRestrict u.ker = w := LinearMap.ext hgRes
  let t : ℝ := g v - z v
  let q : ℤ := round t
  have hg : g = z + t • u := difference_of_extensions u hv1 z g (hgRes'.trans hzRes.symm)
  let f : Dual ℝ E := z + (q : ℝ) • u
  have hfI : IntegralOn L f := integral_add_integer_multiple hu hzI q
  have hfRes : f.domRestrict u.ker = w := by
    ext x
    have hx : u (x : E) = 0 := x.property
    change z (x : E) + (q : ℝ) * u (x : E) = w x
    rw [hx, mul_zero, add_zero]
    exact DFunLike.congr_fun hzRes x
  have hf0 : f ≠ 0 := by
    intro hf
    apply hw0
    rw [← hfRes, hf]
    rfl
  have hfW : WidthBound p f (M + h/2) := by
    intro x
    have heq : f x = g x + ((q : ℝ)-t) * u x := by
      have hEval := DFunLike.congr_fun hg x
      change g x = z x + t * u x at hEval
      change z x + (q : ℝ) * u x = g x + ((q : ℝ)-t) * u x
      rw [hEval]
      ring
    have hround : |(q : ℝ)-t| ≤ 1/2 := by simpa only [abs_sub_comm] using abs_sub_round t
    have hgb : |g x| ≤ M * p x := hgW x
    rw [heq]
    calc
      _ ≤ |g x| + |((q : ℝ)-t) * u x| := abs_add_le _ _
      _ ≤ M * p x + (1/2) * (h * p x) := by
        rw [abs_mul]
        exact add_le_add hgb (mul_le_mul hround (hU x) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  linarith [hMin f hfI hf0 _ hfW]

/-- Checking the support on the gauge unit ball is exactly the
homogeneous bound, even if the seminorm has a nontrivial kernel. -/
theorem widthBound_iff_on_unit_ball (p : Seminorm ℝ E) (f : Dual ℝ E)
    {r : ℝ} (hr : 0 ≤ r) :
    WidthBound p f r ↔ ∀ x, p x ≤ 1 → |f x| ≤ r := by
  constructor
  · intro h x hx
    exact (h x).trans (by simpa using mul_le_mul_of_nonneg_left hx hr)
  · intro h x
    by_cases hzero : p x = 0
    · rw [hzero, mul_zero]
      by_contra! hAbs
      let c := (r+1)/|f x|
      have hc : 0 < c := div_pos (by linarith) hAbs
      have hxA : p (c • x) ≤ 1 := by simp [map_smul_eq_mul, hzero]
      have hcx := h _ hxA
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc] at hcx
      have hProd : c * |f x| = r + 1 := div_mul_cancel₀ _ hAbs.ne'
      linarith
    · have hp : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hzero)
      have hxA : p ((p x)⁻¹ • x) ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
      have hcx := h _ hxA
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p x)⁻¹)] at hcx
      apply (div_le_iff₀ hp).mp
      simpa [div_eq_mul_inv, mul_comm] using hcx

/-- One covering step in (7). Move to the nearest integer level using
an actual support maximizer, then invoke the lower-dimensional cover. -/
theorem cover_of_kernel_cover (p : Seminorm ℝ E) (L : Submodule ℤ E)
    (u : Dual ℝ E) (hSplit : PrimitiveOn L u) {h r : ℝ} (hh : 0 < h)
    (hSupport : ∃ a, p a ≤ 1 ∧ u a = h)
    (hCover : Covers (p.comp u.ker.subtype) (sectionLattice L u) r) :
    Covers p L (1 / (2*h) + r) := by
  obtain ⟨v, hv, hv1⟩ := hSplit
  obtain ⟨a, ha, hua⟩ := hSupport
  intro x
  let q : ℤ := round (u x)
  let t : ℝ := (u x - (q : ℝ))/h
  let y : E := x - t • a
  have hy : u y = (q : ℝ) := by
    dsimp only [y, t]
    rw [map_sub, map_smul, smul_eq_mul, hua, div_mul_cancel₀ _ hh.ne']
    ring
  have hqv : u (q • v) = (q : ℝ) := by rw [map_zsmul_real, hv1, mul_one]
  let xk : u.ker := ⟨y - q • v, by
    change u (y - q • v) = 0
    rw [map_sub, hy, hqv, sub_self]⟩
  obtain ⟨z, hz, hdist⟩ := hCover xk
  have hzL : (z : E) ∈ L := hz
  have heq : x - (q • v + (z : E)) = t • a + ((xk : E) - (z : E)) := by
    change x - (q • v + (z : E)) = t • a + ((x-t • a-q • v) - (z : E))
    abel
  refine ⟨q • v + (z : E), L.add_mem (L.smul_mem q hv) hzL, ?_⟩
  have ht : |t| ≤ 1/(2*h) := by
    change |(u x - (round (u x) : ℝ))/h| ≤ 1/(2*h)
    rw [abs_div, abs_of_pos hh]
    calc
      _ ≤ (1/2)/h := div_le_div_of_nonneg_right (abs_sub_round (u x)) hh.le
      _ = _ := by rw [div_div]
  have hStep : p (t • a) ≤ 1/(2*h) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg t)).trans_eq (mul_one _) |>.trans ht
  rw [heq]
  exact (map_add_le_add p _ _).trans (add_le_add hStep hdist)

/-- Integral forms separate points; this is inherited by sections.
The usual coordinate forms verify this property for the standard grid. -/
def DualSeparates (L : Submodule ℤ E) : Prop :=
  ∀ x : E, x ≠ 0 → ∃ f : Dual ℝ E, IntegralOn L f ∧ f x ≠ 0

theorem section_dualSeparates (L : Submodule ℤ E) (hSep : DualSeparates L) (u : Dual ℝ E) :
    DualSeparates (sectionLattice L u) := by
  intro x hx
  have hx0 : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨f, hf, hfx⟩ := hSep (x : E) hx0
  exact ⟨f.domRestrict u.ker, fun y hy => hf (y : E) hy, hfx⟩

theorem section_lattice_spans (L : Submodule ℤ E) (hSpan : Submodule.span ℝ (L : Set E) = ⊤)
    (u : Dual ℝ E) (hu : IntegralOn L u) (hSplit : PrimitiveOn L u) :
    Submodule.span ℝ (sectionLattice L u : Set u.ker) = ⊤ := by
  obtain ⟨v, hv, hv1⟩ := hSplit
  let W := Submodule.span ℝ (sectionLattice L u : Set u.ker)
  let proj := kernelProjection u v hv1
  have hLe : Submodule.span ℝ (L : Set E) ≤ W.comap proj := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (kernelProjection_mem_sectionLattice L u hu hv hv1 hx)
  rw [hSpan] at hLe
  apply top_unique
  intro x _
  have hx : proj (x : E) ∈ W := hLe (Submodule.mem_top : (x : E) ∈ (⊤ : Submodule ℝ E))
  simpa only [proj, kernelProjection_on_kernel] using hx

end Algebra

section Geometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The source's gauge, with symmetry, convexity and a neighborhood of zero. -/
noncomputable def bodyGauge (A : Set E) (hConv : Convex ℝ A)
    (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A) : Seminorm ℝ E :=
  gaugeSeminorm ((balanced_iff_neg_mem hConv).mpr hSym) hConv
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hOrigin))

theorem bodyGauge_unit_le_iff (A : Set E) (hClosed : IsClosed A) (hConv : Convex ℝ A)
    (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A) (x : E) :
    bodyGauge A hConv hSym hOrigin x ≤ 1 ↔ x ∈ A := by
  change gauge A x ≤ 1 ↔ x ∈ A
  rw [gauge_le_one_iff_mem_closure hConv (mem_interior_iff_mem_nhds.mp hOrigin), hClosed.closure_eq]

theorem bodyGauge_width_iff (A : Set E) (hClosed : IsClosed A) (hConv : Convex ℝ A)
    (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A)
    (f : Dual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    WidthBound (bodyGauge A hConv hSym hOrigin) f r ↔ ∀ x ∈ A, |f x| ≤ r := by
  rw [widthBound_iff_on_unit_ball _ _ hr]
  simp only [bodyGauge_unit_le_iff A hClosed hConv hSym hOrigin]

variable [FiniteDimensional ℝ E]

/-- The actual supporting width, defined on the seminorm unit ball.
Compactness gives attainment, so all uses of this supremum are witnessed. -/
noncomputable def dualWidth (p : Seminorm ℝ E) (f : Dual ℝ E) : ℝ :=
  sSup ((fun x => |f x|) '' {x | p x ≤ 1})

theorem dualWidth_attained (p : Seminorm ℝ E) (hp : IsCompact {x | p x ≤ 1})
    (f : Dual ℝ E) :
    (∃ x, p x ≤ 1 ∧ f x = dualWidth p f) ∧ 0 ≤ dualWidth p f ∧
      WidthBound p f (dualWidth p f) := by
  let U : Set E := {x | p x ≤ 1}
  obtain ⟨a, ha, hMax⟩ := hp.exists_isMaxOn (show U.Nonempty from ⟨0, by simp [U]⟩)
    (f.continuous_of_finiteDimensional.abs.continuousOn)
  have hGreat : IsGreatest ((fun x => |f x|) '' U) |f a| := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hMax hx
  have hEq : dualWidth p f = |f a| := hGreat.csSup_eq
  have hNonneg : 0 ≤ dualWidth p f := hEq.symm ▸ abs_nonneg _
  refine ⟨?_, hNonneg, (widthBound_iff_on_unit_ball _ _ hNonneg).mpr ?_⟩
  · by_cases hfa : 0 ≤ f a
    · exact ⟨a, ha, (abs_of_nonneg hfa).symm.trans hEq.symm⟩
    · exact ⟨-a, (map_neg_eq_map p a).symm ▸ ha, by
        rw [map_neg, hEq, abs_of_neg (lt_of_not_ge hfa)]⟩
  · intro x hx
    rw [hEq]
    exact hMax hx

private theorem dualWidth_pos_of_ne_zero (p : Seminorm ℝ E)
    (hp : IsCompact {x | p x ≤ 1}) {f : Dual ℝ E} (hf : f ≠ 0) :
    0 < dualWidth p f := by
  obtain ⟨_, h0, hW⟩ := dualWidth_attained p hp f
  by_contra! hneg
  apply hf
  ext x
  have hAbs := (hW x).trans (mul_nonpos_of_nonpos_of_nonneg hneg (apply_nonneg p x))
  exact abs_nonpos_iff.mp hAbs

private theorem dualWidth_le_of_widthBound (p : Seminorm ℝ E)
    (hp : IsCompact {x | p x ≤ 1}) {f : Dual ℝ E} (hf : f ≠ 0)
    {M : ℝ} (hB : WidthBound p f M) :
    dualWidth p f ≤ M := by
  obtain ⟨⟨x, hx, hEq⟩, h0, _⟩ := dualWidth_attained p hp f
  have hM : 0 ≤ M := by
    by_contra! hn
    apply hf
    ext y
    exact abs_nonpos_iff.mp ((hB y).trans (mul_nonpos_of_nonpos_of_nonneg hn.le (apply_nonneg p y)))
  have hFx := (widthBound_iff_on_unit_ball _ _ hM).mp hB x hx
  rwa [hEq, abs_of_nonneg h0] at hFx

/-- There are finitely many integral forms below a given width.
Evaluate on a real basis chosen from the lattice. All coordinates are
integers and lie in finite explicit boxes. -/
private theorem finite_integral_width_le (p : Seminorm ℝ E)
    (hp : IsCompact {x | p x ≤ 1}) (L : Submodule ℤ E)
    (hSpan : Submodule.span ℝ (L : Set E) = ⊤) (M : ℝ) :
    {f : Dual ℝ E | IntegralOn L f ∧ f ≠ 0 ∧ dualWidth p f ≤ M}.Finite := by
  let h : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (L : Set E) := hSpan.ge
  let b := Basis.ofSpan h
  let := Module.Finite.finite_basis b
  let B := fun i => (⌈M * p (b i)⌉ : ℤ)
  let encode := fun (f : Dual ℝ E) i => (⌊f (b i)⌋ : ℤ)
  let S := {f : Dual ℝ E | IntegralOn L f ∧ f ≠ 0 ∧ dualWidth p f ≤ M}
  have hb (i) : b i ∈ L := Basis.ofSpan_subset h ⟨i, rfl⟩
  have hCast (f : Dual ℝ E) (hf : f ∈ S) (i) : (encode f i : ℝ) = f (b i) := by
    obtain ⟨z, hz⟩ := hf.1 _ (hb i)
    simp only [encode, hz, Int.floor_intCast]
  have hMap : Set.MapsTo encode S (Set.univ.pi fun i => Set.Icc (-B i) (B i)) := by
    intro f hf i _
    have hBound := (dualWidth_attained p hp f).2.2 (b i)
    have hAbs : |(encode f i : ℝ)| ≤ (B i : ℝ) := by
      rw [hCast f hf i]
      exact hBound.trans ((mul_le_mul_of_nonneg_right hf.2.2 (apply_nonneg p _)).trans (Int.le_ceil _))
    have hInt : |encode f i| ≤ B i := by exact_mod_cast hAbs
    exact abs_le.mp hInt
  have hInj : Set.InjOn encode S := by
    intro f hf g hg heq
    apply b.ext
    intro i
    rw [← hCast f hf i, ← hCast g hg i, congrFun heq i]
  exact Set.Finite.of_injOn hMap hInj (Set.Finite.pi fun i => Set.finite_Icc (-B i) (B i))

/-- A true shortest nonzero integral normal exists whenever the lattice
spans, its integral forms separate points and the dimension is positive. -/
theorem exists_shortest_integral_normal [Nontrivial E] (p : Seminorm ℝ E)
    (hp : IsCompact {x | p x ≤ 1}) (L : Submodule ℤ E)
    (hSpan : Submodule.span ℝ (L : Set E) = ⊤) (hSep : DualSeparates L) :
    ∃ u : Dual ℝ E, IntegralOn L u ∧ u ≠ 0 ∧
      0 < dualWidth p u ∧ WidthBound p u (dualWidth p u) ∧
      WidthLower p L (dualWidth p u) ∧ (∃ a, p a ≤ 1 ∧ u a = dualWidth p u) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨w, hwI, hwx⟩ := hSep x hx
  have hw0 : w ≠ 0 := by
    intro hw
    exact hwx (by simp [hw])
  let M := dualWidth p w
  let F := {f : Dual ℝ E | IntegralOn L f ∧ f ≠ 0 ∧ dualWidth p f ≤ M}
  have hF : F.Finite := finite_integral_width_le p hp L hSpan M
  have hwF : w ∈ F := ⟨hwI, hw0, le_rfl⟩
  obtain ⟨u, hu, hMin⟩ := Finset.exists_min_image hF.toFinset (dualWidth p)
    ⟨w, hF.mem_toFinset.mpr hwF⟩
  have huF : u ∈ F := hF.mem_toFinset.mp hu
  obtain ⟨hAt, _, hU⟩ := dualWidth_attained p hp u
  refine ⟨u, huF.1, huF.2.1, dualWidth_pos_of_ne_zero p hp huF.2.1, hU, ?_, hAt⟩
  intro f hf hf0 r hr
  have hfLe : dualWidth p f ≤ r := dualWidth_le_of_widthBound p hp hf0 hr
  by_cases hFbound : dualWidth p f ≤ M
  · exact (hMin f (hF.mem_toFinset.mpr ⟨hf, hf0, hFbound⟩)).trans hfLe
  · exact huF.2.2.trans ((le_of_not_ge hFbound).trans hfLe)

theorem section_unit_ball_compact (p : Seminorm ℝ E) (hp : IsCompact {x | p x ≤ 1})
    (u : Dual ℝ E) : IsCompact {x : u.ker | (p.comp u.ker.subtype) x ≤ 1} := by
  have hClosed : IsClosed (u.ker : Set E) :=
    isClosed_eq u.continuous_of_finiteDimensional continuous_const
  exact (u.ker.isClosedEmbedding_subtype hClosed).isCompact_preimage hp

/-- Exact covering estimate (7), by induction on dimension. The lower
bound on widths need not already be known to be attained: each induction
step finds its own shortest integral form, proves it primitive, and
uses the inherited half-width bound. -/
theorem covers_by_dim_width_lower (d : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d →
      ∀ (p : Seminorm ℝ V), IsCompact {x | p x ≤ 1} →
      ∀ (L : Submodule ℤ V), Submodule.span ℝ (L : Set V) = ⊤ → DualSeparates L →
      ∀ {h : ℝ}, 0 < h → WidthLower p L h → Covers p L (((2 : ℝ)^d - 1)/(2*h)) := by
  induction d with
  | zero =>
      intro V _ _ _ hd p _ L _ _ h _ _ x
      have hSub : Subsingleton V := Module.finrank_zero_iff.mp hd
      have hx : x = 0 := hSub.elim _ _
      exact ⟨0, L.zero_mem, by simp [hx]⟩
  | succ d ih =>
      intro V _ _ _ hd p hp L hSpan hSep h hh hLower
      have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hd]; exact Nat.zero_lt_succ _)
      obtain ⟨f, hfI, hf0, hPos, hUpper, hMin, hAt⟩ :=
        exists_shortest_integral_normal p hp L hSpan hSep
      let s := dualWidth p f
      have hhs : h ≤ s := hLower f hfI hf0 s hUpper
      have hSplit := primitive_of_shortest p L hSpan f hfI hf0 hPos hUpper hMin
      have hDim : Module.finrank ℝ f.ker = d := by
        have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
        omega
      have hCover := ih hDim (p.comp f.ker.subtype) (section_unit_ball_compact p hp f)
        (sectionLattice L f) (section_lattice_spans L hSpan f hfI hSplit) (section_dualSeparates L hSep f)
        (show 0 < s/2 by positivity) (half_width_lower_on_section p L f hfI hSplit hUpper hMin)
      have hStep := cover_of_kernel_cover p L f hSplit hPos hAt hCover
      have hEq : 1 / (2*s) + ((2 : ℝ)^d - 1) / (2*(s/2)) =
          ((2 : ℝ)^(d+1)-1)/(2*s) := by
        rw [pow_succ]
        field_simp [hPos.ne']
        ring
      have hNumer : 0 ≤ (2 : ℝ)^(d+1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      have hCompare : ((2 : ℝ)^(d+1)-1)/(2*s) ≤ ((2 : ℝ)^(d+1)-1)/(2*h) :=
        div_le_div_of_nonneg_left hNumer (by positivity) (mul_le_mul_of_nonneg_left hhs (by norm_num))
      intro x
      obtain ⟨y, hy, hdist⟩ := hStep x
      exact ⟨y, hy, hdist.trans (hEq.le.trans hCompare)⟩

/-- The width hypothesis stated directly on the actual closed body. -/
def BodyWidthLower (A : Set E) (L : Submodule ℤ E) (h : ℝ) : Prop :=
  ∀ f : Dual ℝ E, IntegralOn L f → f ≠ 0 → ∀ r : ℝ, (∀ x ∈ A, |f x| ≤ r) → h ≤ r

omit [FiniteDimensional ℝ E] in
private theorem bodyGauge_widthLower (A : Set E) (hClosed : IsClosed A)
    (hConv : Convex ℝ A) (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A)
    (L : Submodule ℤ E) {h : ℝ} (hLower : BodyWidthLower A L h) :
    WidthLower (bodyGauge A hConv hSym hOrigin) L h := by
  intro f hfI hf0 r hr
  have hr0 : 0 ≤ r := by
    by_contra! hn
    apply hf0
    ext x
    exact abs_nonpos_iff.mp
      ((hr x).trans (mul_nonpos_of_nonpos_of_nonneg hn.le (apply_nonneg _ _)))
  exact hLower f hfI hf0 r ((bodyGauge_width_iff A hClosed hConv hSym hOrigin f hr0).mp hr)

omit [FiniteDimensional ℝ E] in
/-- (6), phrased in the actual central section of the body. Primitivity
is derived from exact minimality and spanning, not a new premise. -/
theorem body_section_half_width_lower (A : Set E) (hClosed : IsClosed A)
    (hConv : Convex ℝ A) (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A)
    (L : Submodule ℤ E) (hSpan : Submodule.span ℝ (L : Set E) = ⊤)
    (u : Dual ℝ E) (hu : IntegralOn L u) (hu0 : u ≠ 0)
    {h : ℝ} (hh : 0 < h) (hU : ∀ x ∈ A, |u x| ≤ h) (hLower : BodyWidthLower A L h) :
    BodyWidthLower ((fun x : u.ker => (x : E)) ⁻¹' A) (sectionLattice L u) (h/2) := by
  let p := bodyGauge A hConv hSym hOrigin
  have hMin := bodyGauge_widthLower A hClosed hConv hSym hOrigin L hLower
  have hUp := (bodyGauge_width_iff A hClosed hConv hSym hOrigin u hh.le).mpr hU
  have hSplit := primitive_of_shortest p L hSpan u hu hu0 hh hUp hMin
  intro w hw hw0 r hwBound
  have hr : 0 ≤ r := by
    simpa using hwBound 0 (show (0 : E) ∈ A from interior_subset hOrigin)
  have hrW : WidthBound (p.comp u.ker.subtype) w r := by
    apply (widthBound_iff_on_unit_ball _ _ hr).mpr
    intro x hx
    exact hwBound x ((bodyGauge_unit_le_iff A hClosed hConv hSym hOrigin _).mp hx)
  exact half_width_lower_on_section p L u hu hSplit hUp hMin w hw hw0 r hrW

/-- Direct geometric form of (7): the translates of the indicated
dilate of the actual convex body by its actual lattice cover the space. -/
theorem body_cover_by_width_lower (A : Set E) (hCompact : IsCompact A)
    (hConv : Convex ℝ A) (hSym : ∀ x ∈ A, -x ∈ A) (hOrigin : (0 : E) ∈ interior A)
    (L : Submodule ℤ E) (hSpan : Submodule.span ℝ (L : Set E) = ⊤) (hSep : DualSeparates L)
    {h : ℝ} (hh : 0 < h) (hLower : BodyWidthLower A L h) (hd : 0 < Module.finrank ℝ E) :
    ∀ x : E, ∃ y ∈ L, x-y ∈ (((2 : ℝ)^Module.finrank ℝ E - 1)/(2*h)) • A := by
  let d := Module.finrank ℝ E
  let p := bodyGauge A hConv hSym hOrigin
  let r := ((2 : ℝ)^d - 1)/(2*h)
  have hBall : {x | p x ≤ 1} = A :=
    Set.ext (bodyGauge_unit_le_iff A hCompact.isClosed hConv hSym hOrigin)
  have hp : IsCompact {x | p x ≤ 1} := hBall.symm ▸ hCompact
  have hr : 0 < r := div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.ne')) (by positivity)
  have hCov : Covers p L r := covers_by_dim_width_lower d rfl p hp L hSpan hSep hh
    (bodyGauge_widthLower A hCompact.isClosed hConv hSym hOrigin L hLower)
  intro x
  obtain ⟨y, hy, hdist⟩ := hCov x
  refine ⟨y, hy, Set.mem_smul_set.mpr ⟨r⁻¹ • (x-y), ?_, ?_⟩⟩
  · apply (bodyGauge_unit_le_iff A hCompact.isClosed hConv hSym hOrigin _).mp
    change p (r⁻¹ • (x-y)) ≤ 1
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (inv_mul_cancel₀ hr.ne')
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

end Geometry

end KiwiLean.R193LargeVolume
