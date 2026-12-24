import KiwiLean.R404.Dec24GPSFourCircleTransfer
import KiwiLean.R404.Dec24NolinStripSource
import KiwiLean.R404.Dec24GPSPivotalWindowCore
/-! The *unrestricted* two-white/two-black pivotal bound at all
interpolation biases in a fixed small real near-critical window. The
nonalternating event is not equated with the alternating clock. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter Function MeasureTheory Clock Pivotal
open scoped ENNReal Topology
noncomputable local instance : Fintype FourWords := Fintype.ofFinite _
/-- Fixed r=1, j=4 specialization of Nolin, Thm. 26 (6.1), at the
ordinary Nolin characteristic length and with his fixed cyclic color word. -/
def NolinFourComparison (ε:ℝ):Prop :=
 ∃ν K:ℝ,0<ν ∧ 0≤K ∧ ∃free:Bool,∀p:Bias,|(p:ℝ)-1/2|<ν→∀ k:ℕ,2<k→
   embeddedWindow p (nolinLength ε) k → ∀s:FourWords,
   (siteLaw p).real (fourCyclic free k s.val) ≤ K * (siteLaw KiwiLean.R398.Arm.critical).real (fourCyclic free k s.val)

theorem all_mid_biases {ε q g η d ν:ℝ} (source:PublishedStrips ε q g η)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) d) (vp:0<ν):
    ∃E:ℝ,0<E ∧ ∀k:ℕ,1≤k→∀p:Bias,|(p:ℝ)-1/2| * (k:ℝ)^(3/4:ℝ)≤E →
      |(p:ℝ)-1/2|<ν ∧ embeddedWindow p (nolinLength ε) k := by
  obtain ⟨U,up,Ubd⟩:=axial_upper sharp4.powerOrder
  let h:=min η ν
  let E:=min (h/2) (g/(2*U))
  have hp:0<h:=lt_min source.near vp
  have ep:0<E:=lt_min (half_pos hp) (div_pos source.positive_g (by positivity))
  refine ⟨E,ep,?_⟩
  intro k k1 p small
  have kr:(1:ℝ)≤k:=by exact_mod_cast k1
  have kpow:1≤(k:ℝ)^(3/4:ℝ):=Real.one_le_rpow kr (by norm_num)
  let a:=|(p:ℝ)-1/2|
  have a0:0≤a:=abs_nonneg _
  have near:a<h:=calc
    a = a*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left kpow a0
    _ ≤ E := small
    _ ≤ h/2 := min_le_left _ _
    _ < h := half_lt_self hp
  refine ⟨near.trans_le (min_le_right _ _),?_⟩
  by_cases pc:(p:ℝ)=1/2
  · exact Or.inl pc
  right
  let n:=nolinLength ε p
  have bd:g≤a*(n:ℝ)^2*axialFour n:=source.product _ pc (near.trans_le (min_le_left _ _))
  have np:0<(n:ℝ):=by
    by_contra! h
    have z:(n:ℝ)=0:=le_antisymm h (Nat.cast_nonneg n)
    rw [z] at bd
    linarith only [bd,source.positive_g]
  have ix:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2:=by rw [←Real.rpow_add np];norm_num
  have nbd:(n:ℝ)^2*axialFour n≤U*(n:ℝ)^(3/4:ℝ):=by
    rw [←ix]
    nlinarith only [mul_le_mul_of_nonneg_right (Ubd n) (Real.rpow_nonneg np.le (3/4:ℝ))]
  by_contra! hnk
  have nk:(n:ℝ)≤k:=hnk.le
  have ng:=Real.rpow_le_rpow np.le nk (by norm_num:(0:ℝ)≤3/4)
  have esc:=mul_le_mul_of_nonneg_left ng a0
  have cap:(a*(n:ℝ)^(3/4:ℝ))*U≤E*U:=mul_le_mul_of_nonneg_right (esc.trans small) up.le
  have eU:E*(2*U)≤g:=(le_div_iff₀ (by positivity)).mp (show E≤g/(2*U) from min_le_right _ _)
  have pr:=mul_le_mul_of_nonneg_left nbd a0
  nlinarith only [bd,cap,eU,pr,source.positive_g]

theorem four_window_from_nolin_dglz {D:ℝ→Set Site}{C ε q g η d:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,BoundaryCircle (D R) R C)
    (source:DGLZMixedFour D)(strips:PublishedStrips ε q g η)(nolin:NolinFourComparison ε)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) d):
    ∃E>0,∃H≥1,Window E H := by
  obtain ⟨A,ap,crit⟩:=four_word_power circles source
  obtain ⟨ν,B,vp,bn,free,comp⟩:=nolin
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

#print axioms four_window_from_nolin_dglz
end KiwiLean.R404.Triangular.OrdinaryArms
end
