import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A genuinely convex squared gauge already yields a norm-valued gauge;
this is the elementary final step of the strongly-convex radial body proof. -/
namespace KiwiLean.S0002.GaugeConvex
noncomputable section
open Set
variable {E : Type*}

/-- The sublevel set of the squared gauge is its actual gauge unit ball. -/
lemma squared_sublevel (φ : E→ℝ) (hφ : ∀ x,0≤φ x) :
  {x | (φ x)^2≤1} = {x | φ x≤1} := by
  ext x
  change (φ x)^2≤1 ↔ φ x≤1
  constructor
  · intro h
    by_contra hn
    have H : 1<φ x := lt_of_not_ge hn
    nlinarith [mul_self_lt_mul_self (show 0≤(1:ℝ) by norm_num) H]
  · intro h
    nlinarith [sq_nonneg (φ x),mul_self_le_mul_self (hφ x) h]

variable [AddCommGroup E] [Module ℝ E]

/-- Triangle inequality for the gauge, based on the actual convexity of
its sublevel set and positive real homogeneity. -/
theorem triangle_of_convex_unit (φ : E→ℝ) (hnn : ∀ x,0≤φ x)
    (hz : ∀ x, φ x=0 ↔ x=0) (hh : ∀ (t:ℝ) x, 0≤t → φ (t•x)=t*φ x)
    (hc : Convex ℝ {x | φ x≤1}) (x y : E) : φ (x+y)≤φ x+φ y := by
  by_cases hx : x=0
  · subst x
    rw [zero_add,(hz 0).2 rfl,zero_add]
  by_cases hy : y=0
  · subst y
    rw [add_zero,(hz 0).2 rfl,add_zero]
  have ax : 0<φ x := lt_of_le_of_ne (hnn x) (Ne.symm (fun h => hx ((hz x).1 h)))
  have ay : 0<φ y := lt_of_le_of_ne (hnn y) (Ne.symm (fun h => hy ((hz y).1 h)))
  let a:=φ x;let b:=φ y;let t:=a+b
  have ht : 0<t := add_pos ax ay
  have hmX : a⁻¹•x ∈ {x | φ x≤1} := by
    change φ (a⁻¹•x)≤1
    rw [hh _ _ (inv_nonneg.mpr ax.le),show φ x=a from rfl,inv_mul_cancel₀ ax.ne']
  have hmY : b⁻¹•y ∈ {x | φ x≤1} := by
    change φ (b⁻¹•y)≤1
    rw [hh _ _ (inv_nonneg.mpr ay.le),show φ y=b from rfl,inv_mul_cancel₀ ay.ne']
  have hsum : a/t+b/t=1 := by dsimp [t];field_simp [show a+b≠0 by exact ht.ne']
  have H := hc hmX hmY (div_nonneg ax.le ht.le) (div_nonneg ay.le ht.le) hsum
  change φ ((a/t)•(a⁻¹•x)+(b/t)•(b⁻¹•y))≤1 at H
  have hax : (a/t)*a⁻¹=t⁻¹ := by
    calc (a/t)*a⁻¹ = (a*a⁻¹)*t⁻¹ := by rw [div_eq_mul_inv];ring
         _ = t⁻¹ := by rw [mul_inv_cancel₀ (show a≠0 from ax.ne'),one_mul]
  have hay : (b/t)*b⁻¹=t⁻¹ := by
    calc (b/t)*b⁻¹ = (b*b⁻¹)*t⁻¹ := by rw [div_eq_mul_inv];ring
         _ = t⁻¹ := by rw [mul_inv_cancel₀ (show b≠0 from ay.ne'),one_mul]
  rw [smul_smul,smul_smul,hax,hay,←smul_add,hh _ _ (inv_nonneg.mpr ht.le)] at H
  have H' : φ (x+y)/t≤1 := by simpa [div_eq_mul_inv,mul_comm] using H
  exact (div_le_iff₀ ht).mp H' |>.trans_eq (one_mul t)

/-- Evenness and quadratic convexity of the squared homogeneous gauge
imply the norm axioms; no restriction to planar curves enters. -/
theorem triangle_of_convex_square (φ : E→ℝ) (hnn : ∀ x,0≤φ x)
    (hz : ∀ x, φ x=0 ↔ x=0) (hh : ∀ (t:ℝ) x, 0≤t → φ (t•x)=t*φ x)
    (hc : ConvexOn ℝ univ (fun x => (φ x)^2)) (x y : E) : φ (x+y)≤φ x+φ y := by
  apply triangle_of_convex_unit φ hnn hz hh _ x y
  rw [←squared_sublevel φ hnn]
  simpa using hc.convex_le 1

end
end KiwiLean.S0002.GaugeConvex

#print axioms KiwiLean.S0002.GaugeConvex.triangle_of_convex_unit
