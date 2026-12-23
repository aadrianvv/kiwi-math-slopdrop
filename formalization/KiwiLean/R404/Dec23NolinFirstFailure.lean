import KiwiLean.R404.Dec23NolinCrossingLength
import KiwiLean.R398.HexSquareHalf
/-! Honest first-failure stopping logic on Nolin's literal Bernoulli
square test. The square drift need only be controlled at the very
first bad scale. No characteristic product, offcritical RSW, or
assumed order of the characteristic length is used here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def NoEarlier (ε:ℝ) (p:Icc (0:ℝ) 1) (t:ℕ):Prop :=
  ∀m:ℕ,m<t → ¬below ε p m

theorem NoEarlier.shrink {ε:ℝ}{p q:Icc (0:ℝ) 1}{t k:ℕ} (h:NoEarlier ε p t)
    (close:|(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|)(kt:k≤t):NoEarlier ε q k := by
  intro m mk fail
  apply h m (mk.trans_le kt)
  apply monotone_test _ fail
  change (minority p:ℝ) ≤ (minority q:ℝ)
  rw [minority_formula,minority_formula]
  exact sub_le_sub_left close _

theorem minor_dist (p:Icc (0:ℝ) 1):|(minority p:ℝ)-(critical:ℝ)|=|(p:ℝ)-(critical:ℝ)| := by
  rw [minority_formula]
  change |1/2-|(p:ℝ)-1/2|-1/2|=|(p:ℝ)-1/2|
  rw [show (1:ℝ)/2-|(p:ℝ)-1/2|-1/2= -|(p:ℝ)-1/2| by ring,abs_neg,abs_abs]

/-- At a first bad n, |Pmin(H_n)-1/2| ≤ C|δ|n^(3/4) already
protects the entire small physical window. In particular no divergent
correlation length or existence of a first bad scale is a hypothesis. -/
theorem first_square_protects_window {ε e C:ℝ} (eps:ε<1/2)(ep:0<e)(Cp:0<C)
    (drift:∀(p:Icc (0:ℝ) 1)(n:ℕ),0<n → NoEarlier ε p n →
      |(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ)≤e →
      |(siteLaw (minority p)).real (horizontalRect 0 0 n n)-
        (siteLaw critical).real (horizontalRect 0 0 n n)| ≤
        C*(|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ))) :
    ∃b:ℝ,0<b ∧ ∀(p:Icc (0:ℝ) 1)(t:ℕ),
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1) := by
  let b:=min e (((1/2:ℝ)-ε)/(2*C))
  have gap:0<(1/2:ℝ)-ε:=sub_pos.mpr eps
  have two:0<2*C:=by positivity
  refine ⟨b,lt_min ep (div_pos gap two),?_⟩
  intro p t small m mt bad
  let has:∃j:ℕ,below ε p j:=⟨m,bad⟩
  let n:=Nat.find has
  have failed:below ε p n:=Nat.find_spec has
  have nt:n≤t:=(Nat.find_min' has bad).trans (by omega)
  have first:NoEarlier ε p n:=fun j hj=>Nat.find_min has hj
  have cost:|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ)≤b:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast nt) (by norm_num))
      (abs_nonneg _)).trans small
  have h:=drift p n failed.1 first (cost.trans (min_le_left _ _))
  rw [critical_square_crossing_half failed.1] at h
  have k: (|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ))*(2*C) ≤ 1/2-ε:=
    (le_div_iff₀ two).mp (cost.trans (min_le_right _ _))
  have hz:=neg_le_abs ((siteLaw (minority p)).real (horizontalRect 0 0 n n)-1/2)
  nlinarith only [hz,h,k,failed.2,eps]

#print axioms first_square_protects_window
end KiwiLean.R404.Triangular.Nolin