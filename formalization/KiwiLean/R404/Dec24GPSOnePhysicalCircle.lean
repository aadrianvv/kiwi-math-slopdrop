import KiwiLean.R404.Dec24GPSPrintedFourWindow
/-! An actual fixed regular integer inner circle suffices: no assumptions about
every small-radius member of the externally discretized domain family.
DGLZ §2.4 (2.3) defines P_4 using four disjoint arms, not all of one
colour; §1.1 (1.6) bounds it by a constant times R^(-5/4), whereas the
alternating (1.7) supplies the sharp scalar for the separate time change. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter Function MeasureTheory Clock Pivotal
open scoped ENNReal Topology
noncomputable local instance fixedCircleWordFintype : Fintype FourWords := Fintype.ofFinite _
def FixedCircleFourUpper (D:ℝ→Set Site)(C:ℝ):Prop :=
  ∃a:ℕ, 4+(C+1)<(a:ℝ) ∧ BoundaryCircle (D a) a C ∧
   ∃A:ℝ,0≤A ∧ ∀ᶠ R:ℝ in atTop,
     (siteLaw KiwiLean.R398.Arm.critical).real (mixedFourAnnulus (D a) (D R)) ≤ A*R^(-(5/4:ℝ))

theorem four_word_power_one_inner {D:ℝ→Set Site}{C:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,BoundaryCircle (D R) R C)(source:FixedCircleFourUpper D C):
    ∃A:ℝ,0≤A ∧ ∀ᶠ k:ℕ in atTop,∀free (s:FourWords),
      (siteLaw KiwiLean.R398.Arm.critical).real (fourCyclic free k s.val) ≤ A*(k:ℝ)^(-(5/4:ℝ)) := by
  obtain ⟨i,low,inner,A,ap0,src⟩:=source
  let e:=-(5/4:ℝ)
  let Z:=A/(4:ℝ)^e
  have lim:Tendsto (fun n:ℕ=>(n:ℝ)/4) atTop atTop:=by
    simpa [div_eq_mul_inv,mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<(4:ℝ)⁻¹ by norm_num)
  refine ⟨Z,div_nonneg ap0 (Real.rpow_nonneg (by norm_num) _),?_⟩
  filter_upwards [lim.eventually circles,lim.eventually src,lim.eventually_gt_atTop ((i:ℝ)+2*(C+1)+1),
      lim.eventually_gt_atTop ((C+1)+1)] with k outer bound large bnd free s
  have sub:=four_word_to_actual_annulus inner outer (by linarith only [low])
    (by linarith only [large]) (by linarith only [bnd]) free s
  calc _ ≤ _ := measureReal_mono sub
       _ ≤ _ := bound
       _ = _ := by dsimp only [Z,e]; rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)];ring

theorem window_from_one_inner {D:ℝ→Set Site}{C ε q g η d:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,BoundaryCircle (D R) R C)
    (source:FixedCircleFourUpper D C)(strips:PublishedStrips ε q g η)(nolin:PrintedNolinFour ε)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) d):
    ∃E>0,∃H≥1,Window E H := by
  obtain ⟨A,ap,crit⟩:=four_word_power_one_inner circles source
  obtain ⟨ν,B,vp,bn,free,comp⟩:=nolin.comparison
  obtain ⟨E,ep,all⟩:=all_mid_biases strips sharp4 vp
  obtain ⟨N,tail⟩:=eventually_atTop.mp (crit.and (eventually_gt_atTop 2))
  let C1:ℝ:=(Fintype.card FourWords:ℝ)*(B*A)
  let H:=max 1 (max C1 ((N:ℝ)^(5/4:ℝ)))
  refine ⟨E,ep,H,le_max_left _ _,?_⟩
  intro k k1 p small
  have kr:(1:ℝ)≤k:=by exact_mod_cast k1
  have kp:0<(k:ℝ):=zero_lt_one.trans_le kr
  by_cases nk:N≤k
  · obtain ⟨h,hh⟩:=tail k nk
    obtain ⟨near,window⟩:=all k k1 p small
    have one (s:FourWords) : (siteLaw p).real (fourCyclic free k s.val) ≤ B*(A*(k:ℝ)^(-(5/4:ℝ))) :=
      (comp p near _ hh window s).trans (mul_le_mul_of_nonneg_left (h free s) bn)
    calc
      _ ≤ _ := measureReal_mono (four_box_covered free hh)
      _ ≤ _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _s:FourWords,B*(A*(k:ℝ)^(-(5/4:ℝ))) := Finset.sum_le_sum (fun s _=>one s)
      _ = C1*(k:ℝ)^(-(5/4:ℝ)) := by simp only [C1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg kp.le _)
  · rw [Real.rpow_neg kp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos kp _)]
    have nbound:(k:ℝ)≤N:=by exact_mod_cast (le_of_not_ge nk)
    exact (mul_le_mul_of_nonneg_right (show boxMass p k≤1 from measureReal_le_one) (Real.rpow_nonneg kp.le _)).trans
      (by rw [one_mul]; exact (Real.rpow_le_rpow kp.le nbound (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

#print axioms window_from_one_inner
end KiwiLean.R404.Triangular.OrdinaryArms
end
