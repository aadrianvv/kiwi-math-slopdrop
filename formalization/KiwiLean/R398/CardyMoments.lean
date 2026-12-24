import KiwiLean.R398.CardyRow

/-!
# Solving the two Cardy equations for the signed tip moments (8)

The same approximation constants work for every sufficiently large
choice of angular layer K. This order of quantifiers is needed for the
subsequent occupation argument.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def combined (A R S : ℝ) := A + R + (R+S)/separation

theorem combined_ge {A R S : ℝ} (rp : 0 ≤ R) (sp : 0 ≤ S) : A ≤ combined A R S := by
  have p := separation_pos
  unfold combined
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right rp) (by positivity)

theorem solve {x y : Triple} {u v t A R S : ℝ} (ap : 0 ≤ A) (rp : 0 ≤ R)
    (tp : 0 ≤ t) (reg : |k x-k regular| ≤ separation) (sk : |k y-k skew| ≤ separation)
    (r : |u + k x*v| ≤ R*t) (s : |u + k y*v| ≤ S*t) :
    |u| ≤ combined A R S * t ∧ |v| ≤ combined A R S * t := by
  obtain ⟨le,gap⟩ := independent reg sk
  have p := separation_pos
  have est : |v| ≤ (R+S)/separation*t := by
    have q := (abs_sub (u+k y*v) (u+k x*v)).trans (add_le_add s r)
    rw [show (u+k y*v) - (u+k x*v) = (k y-k x)*v by ring,abs_mul,
      abs_of_pos (p.trans_le gap)] at q
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    linarith only [q,mul_le_mul_of_nonneg_right gap (abs_nonneg v)]
  unfold combined
  constructor
  · have f := abs_sub (u+k x*v) (k x*v)
    rw [add_sub_cancel_right,abs_mul] at f
    linarith only [f,r,est,mul_nonneg ap tp,mul_le_mul_of_nonneg_right le (abs_nonneg v)]
  · linarith only [est,mul_nonneg (add_nonneg ap rp) tp]

def measuredK (A J H : ℝ) := combined A (rowBound regular A J) (rowBound skew A H)

theorem measured_ge {A J H : ℝ} (ap : 0 ≤ A) (jp : 0 < J) (hp : 0 < H) :
    A ≤ measuredK A J H :=
  combined_ge (rowBound_pos regular_mem ap jp).le (rowBound_pos skew_mem ap hp).le

def Inspected (B₀ : Block) (ε K A : ℝ) : Prop :=
  ∃ (w : Config → ℝ) (S V : Survey B₀), Lift B₀ ε K A w ∧
    Observed S regular (mesh ε) A w ∧ Observed V skew (mesh ε) A w

theorem Inspected.driving {B₀ : Block} {ε K A r s J H : ℝ} (ins : Inspected B₀ ε K A)
    (test : B₀.Testable) (ep : 0 < ε) (ap : 0 ≤ A)
    (R : Uniform regular A r J) (P : Uniform skew A s H)
    (small : mesh ε ≤ min r s) : ∃ w, Driving B₀ ε K (measuredK A J H) w := by
  obtain ⟨w,S,V,h,reg,sk⟩ := ins
  have up := mesh_pos ep
  have mp := B₀.mass_nonneg
  have rp := rowBound_pos regular_mem ap R.error
  obtain ⟨c,x⟩ := reg.row h test regular_mem up (small.trans (min_le_left _ _)) R
  obtain ⟨d,y⟩ := sk.row h test skew_mem up (small.trans (min_le_right _ _)) P
  obtain ⟨a,b⟩ := solve ap rp.le (by positivity) c d x y
  refine ⟨w,h.gap,h.jump,h.integrable,h.second_int,h.tip,h.stop,h.left,?_,?_,?_⟩
  · intro far ω mem
    exact (h.shift far ω mem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (measured_ge ap R.error P.error) up.le)
      (h.jump ω mem).elapsed)
  · rw [mul_assoc];exact a
  · rw [mul_assoc];exact b

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
