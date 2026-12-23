import KiwiLean.R404.Dec23CoarseOneArmEnvelope
import KiwiLean.R404.Dec23NolinQualifiedWordRanges
/-! Genuine four-arm-only route, independent of any hypothesis about
six arms (including their critical probability). This suffices for
bulk rectangle drift, Fisher trials, and the positive marked record.
Constants and first admissible scales can vary with each four-word. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

def FixedFourOrder (D:ℝ→Set Site):Prop:=
  ∀u:ℝ,1≤u→∃C:ℝ,∀ᶠ v:ℝ in atTop,PhysicalArm.weight D critical 4 u v*v^(5/4:ℝ)≤C

theorem polychromatic_four_at_each_start {D:ℝ→Set Site} {B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D)(N:ℕ):
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(t:ℕ),1≤t →
      weight critical w N t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith
  let u:=k*((N:ℝ)+1)
  have u1:1≤u:=by
    dsimp only [u]
    nlinarith only [k8,mul_nonneg kp.le (Nat.cast_nonneg N)]
  obtain ⟨C,VL⟩:=raw u u1
  obtain ⟨V,beyond⟩:=eventually_atTop.1 VL
  let T:=max 2 (max (2*k^2*((N:ℝ)+1)+2) (V*k+2))
  refine ⟨max 1 (max (C*(2*k)^(5/4:ℝ)) (T^(5/4:ℝ))),le_max_left _ _,?_⟩
  intro w t t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have bt:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:T≤(t:ℝ)
  · have T2:2≤(t:ℝ):=(le_max_left _ _).trans large
    have Ts:=((le_max_left (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have Tv:=((le_max_right (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have wid:2*(padding B)^2*((N+1:ℕ):ℝ)≤((t-1:ℕ):ℝ):=by
      rw [bt,Nat.cast_add,Nat.cast_one];change 2*k^2*((N:ℝ)+1)≤(t:ℝ)-1;linarith
    have R:=beyond (((t-1:ℕ):ℝ)/k) (by rw [bt];apply (le_div_iff₀ kp).mpr;linarith only [Tv])
    let P:=PhysicalArm.weight D critical 4 u (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w N t≤P:=by
      simpa only [P,PhysicalArm.weight,weight,u,k,Nat.cast_add,Nat.cast_one] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (le_rfl : N+1≤N+1) wid) (measure_ne_top _ _))
    have O:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by
      rw [bt];apply (div_le_div_iff₀ (by positivity) kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right T2 kp.le]
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num)) (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) (show weight critical w N t≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem qualify_four_constants {ε:ℝ}{j:ℕ}(each:∀w:MixedWord j,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
      ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t:=by
  classical
  choose counts cost good using each
  let N:=1+∑w,counts w
  let G:ℝ:=1+∑w,|cost w|
  have N1:1≤N:=by dsimp only [N];omega
  have G1:1≤G:=by dsimp only [G];linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun w _=>abs_nonneg (cost w))]
  refine ⟨N,G,N1,G1,?_⟩
  intro w s t ns st p h
  by_cases ref:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have ns':counts w≤s:=by
    have le:counts w≤∑v,counts v:=Finset.single_le_sum (f:=counts) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
    dsimp only [N] at ns;omega
  have upper:cost w≤G:=by
    have le:|cost w|≤∑v,|cost v|:=Finset.single_le_sum (f:=fun v=>|cost v|) (fun _ _=>abs_nonneg _) (Finset.mem_univ w)
    dsimp only [G];linarith only [le,le_abs_self (cost w)]
  exact (good w s t ns' st p ref ((noEarlier_iff_le_firstSquare ε p t).1 h)).trans
    (mul_le_mul_of_nonneg_right upper measureReal_nonneg)

theorem four_without_any_six {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(four:∀w:MixedWord 4,QualifiedWord ε w):
    ∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ)):=by
  obtain ⟨N,G,N1,G1,word⟩:=qualify_four_constants four
  obtain ⟨K,_K1,F⟩:=polychromatic_four_at_each_start disks raw N
  have G0:=zero_le_one.trans G1
  let a:ℝ:=(N:ℝ)+1
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  let d4:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let U:=max (a^(5/4:ℝ)) (d4*G*K)
  refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
  intro t t1 p hp x
  have pt:0<(t:ℝ):=by exact_mod_cast t1
  by_cases large:N+1<t
  · have h(w:MixedWord 4):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
      apply (word w N t le_rfl large p hp).trans
      apply mul_le_mul_of_nonneg_left _ G0
      rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
      exact F w t t1
    have v:=sum_late_words p x (cropped_four N1 large x) h
    exact v.trans ((by ring : d4*(G*(K*(t:ℝ)^(-(5/4:ℝ))))=(d4*G*K)*(t:ℝ)^(-(5/4:ℝ))).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
    refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
    apply (Real.rpow_le_rpow pt.le _ (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _)
    dsimp only [a];exact_mod_cast (show t≤N+1 by omega)

theorem guard_and_window_only_four {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    {a U:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U):
    ∃b:ℝ,0<b ∧ (∃K:ℝ,1≤K ∧ Clock.Window b K) ∧
      ∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1):=by
  obtain ⟨K,K1,box⟩:=four_without_any_six disks raw four
  obtain ⟨M,C,M0,Cp,diff⟩:=square_russo_of_onearm_order ap one K K1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp diff box
  exact ⟨b,bp,⟨K,K1,fun t tp p small=>box t tp p ((good p t small).shrink le_rfl (Nat.le_succ _)) 0⟩,good⟩
#print axioms four_without_any_six
#print axioms guard_and_window_only_four
end KiwiLean.R404.Triangular.Nolin