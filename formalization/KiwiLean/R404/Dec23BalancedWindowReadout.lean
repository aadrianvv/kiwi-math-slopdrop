import KiwiLean.R404.Dec23FlexibleQueryWeight
import KiwiLean.R404.Dec23CenteredFourBox
import KiwiLean.R404.TriangularPivotalColorSwap
/-! Honest readout of the balanced four-arm result at both physical
Bernoulli biases. The six-arm input need only be controlled at/above
critical; no asymmetric six-color test on the other side is inferred. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem balanced_window_from_positive_queries {K δ:ℝ}(K1:1≤K)
    (bound:∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤δ→
      (siteLaw p).real Q.event≤K*anchorWeight Q):
    Clock.Window δ (K*(2:ℝ)^(5/4:ℝ)):=by
  let C:=K*(2:ℝ)^(5/4:ℝ)
  have C1:1≤C:=one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num) (by norm_num))
  have pos(t:ℕ) (t1:1≤t) (p:Icc (0:ℝ) 1) (cp:(critical:ℝ)≤p) (dose:((p:ℝ)-critical)*(t:ℝ)^(3/4:ℝ)≤δ):
      Clock.boxMass p t≤C*(t:ℝ)^(-(5/4:ℝ)):=by
    by_cases small:t=1
    · subst t
      simpa only [Nat.cast_one,Real.one_rpow,mul_one] using (show Clock.boxMass p 1≤1 from measureReal_le_one).trans C1
    have t2:2≤t:=by omega
    let A:ShellQuery:=⟨0,2,2,t,Or.inl rfl,by decide,t2⟩
    have cap:=bound A p cp dose
    have included:{w|FourBox w 0 t}⊆A.event:=by
      rintro w ⟨W⟩
      exact ⟨recut W (by decide:1<2) t2⟩
    apply ((measureReal_mono included (measure_ne_top _ _)).trans cap).trans_eq
    change K*(((2:ℕ):ℝ)/t)^(phaseExponent 2 2)=C*(t:ℝ)^(-(5/4:ℝ))
    rw [show phaseExponent 2 2=(5/4:ℝ) by norm_num [phaseExponent],Real.div_rpow (by positivity) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _)]
    dsimp only [C]
    push_cast
    ring
  intro t t1 p small
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · rw [abs_of_nonneg (sub_nonneg.mpr cp)] at small
    exact pos t t1 p cp small
  · let q:=unitInterval.symm p
    have cq:(critical:ℝ)≤q:=by
      change 1/2≤1-(p:ℝ)
      change (p:ℝ)≤1/2 at pc
      linarith only [pc]
    have gap:(q:ℝ)-(critical:ℝ)=|(p:ℝ)-(critical:ℝ)|:=by
      rw [abs_of_nonpos (sub_nonpos.mpr pc)]
      change 1-(p:ℝ)-1/2= -((p:ℝ)-1/2)
      ring
    have comp:Clock.boxMass p t≤Clock.boxMass q t:=by
      simpa only [Clock.boxMass,q,dual_dual] using four_flip_prob q 0 t
    exact comp.trans (pos t t1 q cq (gap.symm ▸ small))

#print axioms balanced_window_from_positive_queries
end KiwiLean.R404.Triangular.ArmMenger