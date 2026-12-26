import KiwiLean.S0009.Correlation
import KiwiLean.S0009.Reach

/-! A killed walk has a uniformly positive chance to end within
two spatial units of its origin, with either prescribed parity.
Prepending one up-step is sufficient to adjust the parity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

namespace Tilt
variable (V : Tilt)

def arrives (z : ℤ) := join (pass z) univ

lemma arrival (z : ℤ) :
    V.experiment.real (arrives z) = V.corr z := by
  rw [measureReal_def,arrives,V.before_kill (pass_stop _)]
  exact V.killed_pass z

def Far (V : Tilt) (u : ℝ) : Set Word :=
  {w | ∃ v t : Word, v++t=w ∧ u ≤ V.dist (tip v)}

lemma far_killed (u : ℝ) :
    V.experiment.real (V.Far u) ≤ 2*exp (-u/2) := by
  let k := ⌈u/V.speed⌉₊
  have E := V.speed_pos
  have L : u ≤ k*V.speed := (div_le_iff₀ E).mp (Nat.le_ceil _)
  have H : V.Far u ⊆ arrives k ∪ arrives (-↑k) := by
    rintro _ ⟨v,t,rfl,hv⟩
    have B : k ≤ (tip v).natAbs := Nat.ceil_le.mpr ((div_le_iff₀ E).mpr hv)
    rcases le_total 0 (tip v) with e|e
    · obtain ⟨w,hw,q,rfl⟩ := crosses (w := v) (z := k) (Or.inl ⟨by omega,by omega⟩)
      exact Or.inl ⟨w,hw,q++t,mem_univ _,by simp⟩
    obtain ⟨w,hw,q,rfl⟩ := crosses (w := v) (z := -↑k) (Or.inr ⟨by omega,by omega⟩)
    exact Or.inr ⟨w,hw,q++t,mem_univ _,by simp⟩
  apply (measureReal_mono H).trans
  apply (measureReal_union_le _ _).trans
  rw [V.arrival,V.arrival,corr_neg,two_mul]
  have C : V.corr k ≤ exp (-u/2) := by
    apply (V.corr_small k).trans
    unfold dist
    rw [Int.natAbs_natCast]
    exact exp_le_exp.mpr (by linarith)
  exact add_le_add C C

lemma residual_mass :
    1/16 ≤ V.experiment.real {w | V.dist (tip w) < 15/8} := by
  have Q : exp (-(15/8)/2) ≤ 15/32 := by
    rw [show -(15/8:ℝ)/2 = -(15/32+15/32) by norm_num,exp_neg,←one_div,exp_add,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [add_one_le_exp (15/32:ℝ)]
  let A := {w | V.dist (tip w) < 15/8}
  have H : univ ⊆ A ∪ V.Far (15/8) := by
    intro w _
    rcases lt_or_ge (V.dist (tip w)) (15/8) with p|p
    · exact Or.inl p
    exact Or.inr ⟨w,[],by simp,p⟩
  have L := ((measureReal_mono (μ := V.experiment) H).trans
    (measureReal_union_le _ _)).trans (add_le_add le_rfl (V.far_killed (15/8)))
  rw [probReal_univ] at L
  change _ ≤ V.experiment.real A
  linarith

def residual (V : Tilt) (r m : ℕ) :=
  {w : Word | V.dist (tip w) ≤ 2 ∧ (m+w.length)%2 = r%2}

lemma parity_mass (sp : V.speed ≤ 1/8) (r m : ℕ) :
    1/80 ≤ V.experiment.real (V.residual r m) := by
  let A := {w | V.dist (tip w) < 15/8}
  let B := V.residual r m
  have Q : (fun w : Word => [true]++w) '' (A \ B) ⊆ B := by
    rintro _ ⟨w,⟨a,b⟩,rfl⟩
    have H : (m+w.length)%2 ≠ r%2 := fun q => b ⟨by linarith [show V.dist (tip w) < 15/8 from a],q⟩
    constructor
    · have C : (tip ([true]++w)).natAbs ≤ (tip w).natAbs+1 := by
        simp only [List.singleton_append,tip_cons,step,ite_true];omega
      have T := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C) V.speed_pos.le
      rw [Nat.cast_add,Nat.cast_one] at T
      change V.dist (tip w) < 15/8 at a
      unfold dist at *
      linarith
    simp only [List.singleton_append,List.length_cons]
    omega
  have E : 1/4 ≤ V.killed.up := by
    have H := V.r_speed
    have P := V.rp
    have U := V.ru
    change 1/4 ≤ V.r/(1+V.r^2)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have K : V.killed.up * V.experiment.real (A \ B) ≤ V.experiment.real B := by
    apply le_trans _ (measureReal_mono Q)
    simp only [measureReal_def,experiment,Measure.smul_apply,smul_eq_mul,Coin.append,
      Coin.ticket_cons,Coin.ticket_nil,ite_true,mul_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal V.killed.un]
    exact le_of_eq (by ring)
  have T : A ⊆ B ∪ (A \ B) := fun w h => or_iff_not_imp_left.mpr fun b => ⟨h,b⟩
  have J := (V.residual_mass.trans (measureReal_mono T)).trans (measureReal_union_le _ _)
  change _ ≤ V.experiment.real B
  linarith [mul_le_mul_of_nonneg_right E (measureReal_nonneg (μ := V.experiment) (s := A \ B))]

end Tilt
end KiwiLean.S0009
