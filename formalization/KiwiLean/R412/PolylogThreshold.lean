import KiwiLean.R412.PolylogDensity

/-!
# R412: the polylogarithmic overload threshold of the actual joint grid

The constants are independent of both the number of vertices and the
indexing types of the trees, clusters, anchors and labels. For a clock
with tree factor W of degree p, a polynomial family of simultaneous tests
costs p+24 powers of the ceiling logarithm, with only linear dependence on
the guessed distortion D.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
open Perturbation
variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype E]
  (R : Scheme X J I B L E) {h p q a : ℕ}

namespace Polylog

def load (h : ℕ) : ℝ := 10^14 * ((h:ℝ)+1)^8 * (h:ℝ)^2 * h
def cost (h q : ℕ) : ℝ :=
  4 * (((h:ℝ)+q+2+h) * ((1+80*(part h * sep h)) * (density h * load h)))

omit [Fintype E] in
lemma load_bound (hb : R.b ≤ h) (hΔ : R.Δ ≤ h)
    (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    Bound (Fintype.card X) R.budget (load h * R.D) p := by
  refine ⟨by positivity,?_⟩
  unfold Scheme.budget
  push_cast
  calc
    _ ≤ 10^14 * ((h:ℝ)+1)^8 * (h:ℝ)^2 * ((h:ℝ) * (levels (Fintype.card X):ℝ)^p) * R.D := by
      gcongr
      · norm_num
      exact_mod_cast hW
    _ = _ := by unfold load; ring

lemma threshold_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (hx : R.auxiliary.card ≤ h)
    (hW : R.W ≤ h * levels (Fintype.card X)^p) (ha : a ≤ h * (Fintype.card X)^q) :
    Bound (Fintype.card X) (R.threshold a) (cost h q * R.D) (p+24) := by
  let n := Fintype.card X
  have hd := (depth_bound hn ha).add ((Bound.nat n hx).raise hn (show 0 ≤ 1 by decide))
  have hk := (width_bound hb).mul (sep_bound R hn hb hΔ)
  have hc := ((Bound.fixed n (by norm_num : (0:ℝ) ≤ 80)).mul hk).mul (Bound.level n)
  have hf := ((Bound.fixed n zero_le_one).raise hn (show 0 ≤ 3 by decide)).add hc
  have ht := (density_bound R hn hb hΔ he).mul (load_bound R hb hΔ hW)
  have H := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 4)).mul (hd.mul (hf.mul ht))
  convert H using 1
  · rfl
  · unfold cost
    ring
  · omega

end Polylog

namespace Scheme
open Polylog

theorem threshold_polylog_explicit (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (hx : R.auxiliary.card ≤ h)
    (hW : R.W ≤ h * levels (Fintype.card X)^p) (ha : a ≤ h * (Fintype.card X)^q) :
    R.threshold a ≤ cost h q * R.D * (levels (Fintype.card X):ℝ)^(p+24) :=
  (threshold_bound R hn hb hΔ he hx hW ha).le

theorem threshold_polylog (h p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
    ∀ {X J I E : Type*} {B L : Type} [Fintype X] [Fintype E]
      (R : Scheme X J I B L E) {a : ℕ},
      2 ≤ Fintype.card X → 1 ≤ R.b → R.b ≤ h → R.Δ ≤ h → Fintype.card E ≤ h →
      R.auxiliary.card ≤ h → R.W ≤ h * levels (Fintype.card X)^p →
      a ≤ h * (Fintype.card X)^q →
      R.threshold a ≤ C * R.D * (levels (Fintype.card X):ℝ)^k := by
  refine ⟨max 1 (cost h q),zero_lt_one.trans_le (le_max_left _ _),p+24,?_⟩
  intro X J I E B L _ _ R a hn _ hb hΔ he hx hW ha
  exact (R.threshold_polylog_explicit hn hb hΔ he hx hW ha).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

#print axioms threshold_polylog_explicit
#print axioms threshold_polylog
end Scheme
end KiwiLean.R412.Routing
