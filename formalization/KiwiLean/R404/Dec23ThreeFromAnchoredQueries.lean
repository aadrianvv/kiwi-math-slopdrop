import KiwiLean.R404.Dec23FlexibleQueryWeight
import KiwiLean.R404.Dec23FourArmFisherBootstrap
/-! Close the wall-pivotal cost using only smaller annular queries,
the actual critical one-arm envelope, and a small scalar dose. It is
not an extra homogeneous three-arm stability prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem point_to_annular_four {w:Config}{c:Site}{t:ℕ}(ht:2≤t) (h:FourBox w c t):shellArms 2 w c 2 t:=by
  obtain ⟨W⟩:=h
  exact ⟨recut W (by decide:1<2) ht⟩

def annFourCost (K:ℝ):ℝ:=K*(2:ℝ)^(5/4:ℝ)

theorem annFourCost_ge {K:ℝ}(K1:1≤K):1≤annFourCost K:=
  one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num) (by norm_num))

theorem point_four_from_smaller {Q:ShellQuery}{K a:ℝ}{p u:Icc (0:ℝ) 1}
    (K1:1≤K) (lower:WeightedLowerQueries Q p K anchorWeight) (cu:(critical:ℝ)≤u) (up:(u:ℝ)≤p)
    (inner:2*a<(Q.outer:ℝ)):FourPower u a (annFourCost K):=by
  intro x t t1 ta
  by_cases small:t=1
  · subst t
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using (show (siteLaw u).real {w|FourBox w x 1}≤1 from measureReal_le_one).trans (annFourCost_ge K1)
  have t2:2≤t:=by omega
  let A:ShellQuery:=⟨x,2,2,t,Or.inl rfl,by decide,t2⟩
  have rank:A.rank<Q.rank:=lower_outer_rank A Q (by change t<Q.outer;exact_mod_cast ta.trans_lt inner)
  have cap:=(lower A rank u cu up)
  have included:{w|FourBox w x t}⊆A.event:=fun _ w=>point_to_annular_four t2 w
  apply ((measureReal_mono included (measure_ne_top _ _)).trans cap).trans_eq
  change K*(((2:ℕ):ℝ)/t)^(phaseExponent 2 2)=annFourCost K*(t:ℝ)^(-(5/4:ℝ))
  rw [show phaseExponent 2 2=(5/4:ℝ) by norm_num [phaseExponent],Real.div_rpow (by positivity) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),annFourCost]
  push_cast
  ring

theorem actual_three_from_smaller {Q:ShellQuery}{K a M D:ℝ}{p:Icc (0:ℝ) 1}
    (K1:1≤K) (env:CriticalEnvelope M D) (lower:WeightedLowerQueries Q p K anchorWeight) (cp:(critical:ℝ)≤p)
    (small:2*a<(Q.outer:ℝ)) (range:|(p:ℝ)-(critical:ℝ)| ≤ 1/4)
    (budget:|(p:ℝ)-(critical:ℝ)| * (pivotalSumConstant (completeCoeff M D (tripleCoeff M D (annFourCost K)))*a^(3/4:ℝ))≤1):
    ∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤2*a→
      (siteLaw p).real {w|ThreeAnnulus w x s t}≤tripleCoeff M D (annFourCost K)*((s:ℝ)/t)^(5/16:ℝ):=by
  have ready:FourReady p a (annFourCost K) M D:=by
    refine ⟨range,budget,?_⟩
    intro u hu
    change min (critical:ℝ) (p:ℝ)<(u:ℝ) ∧ (u:ℝ)<max (critical:ℝ) (p:ℝ) at hu
    rw [min_eq_left cp,max_eq_right cp] at hu
    exact point_four_from_smaller K1 lower hu.1.le hu.2.le small
  have four:=point_four_from_smaller K1 lower cp le_rfl small
  have half(v:Icc (0:ℝ) 1) (close:|(v:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|):halfArm v a M:=by
    intro y yp yr
    exact ready.point env (annFourCost_ge K1) y yp (by linarith only [yp,yr]) v close
  exact (four.toMulti env (annFourCost_ge K1) (half _ le_rfl) (half _ (reflected_radius p).le)).three

#print axioms point_four_from_smaller
#print axioms actual_three_from_smaller

end KiwiLean.R404.Triangular.ArmMenger