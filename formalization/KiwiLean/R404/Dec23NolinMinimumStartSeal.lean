import KiwiLean.R404.Dec23NolinMinimumStart
/-! Closing the physical narrow window from the actual finite small
start range present in Nolin, not a comparison for unavailable radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology

theorem actual_arms_from_high_starts {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){N:ℕ}(N1:1≤N){ε G β:ℝ}(word:HighStartWords N ε G)
    (b0:0<β)(b1:β<11/12):
    (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1, NoEarlier ε p t →
       (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)):=by
  obtain ⟨_,_,powers⟩:=disk_powers_of_paper disks.error_nonneg raw b0 b1
  obtain ⟨K,K1,F⟩:=critical_four_fixed_start disks raw N
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  have G0:=zero_le_one.trans word.cost
  let a:ℝ:=(N:ℝ)+1
  have ap:0<a:=by dsimp only [a];positivity
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  have e0:0≤2+β:=by linarith
  let d4:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let d6:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  constructor
  · let U:=max (a^(5/4:ℝ)) (d4*G*K)
    refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
    intro t t1 p hp x
    have pt:0<(t:ℝ):=by exact_mod_cast t1
    by_cases large:N+1<t
    · have h(w:MixedWord 4):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
        apply (word.compare 4 (Or.inl rfl) w N t le_rfl large p hp).trans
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
  · let W:=max 1 (d6*G*J)
    have W1:1≤W:=le_max_left _ _
    let V:=W*a^(2+β)
    refine ⟨V,mul_nonneg (zero_le_one.trans W1) (Real.rpow_nonneg ap.le _),?_⟩
    intro z s t s1 st p hp
    have sp:0<(s:ℝ):=by exact_mod_cast s1
    have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
    have small:(max N s:ℕ)+1≤(N+1)*s:=by
      rcases le_total N s with hs|hn
      · rw [max_eq_right hs,Nat.add_mul,one_mul]
        have :=Nat.mul_le_mul N1 s1
        omega
      · rw [max_eq_left hn]
        exact le_trans (by omega : N+1≤(N+1)*1) (Nat.mul_le_mul_left _ s1)
    have ratio:((max N s:ℕ):ℝ)/(t:ℝ)≤a*((s:ℝ)/(t:ℝ)):=by
      rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ tp.le
      dsimp only [a];exact_mod_cast (show max N s≤(N+1)*s by omega)
    by_cases large:max N s+1<t
    · have normed(w:MixedWord 6):weight p w (max N s) t≤G*(J*(a^(2+β)*((s:ℝ)/(t:ℝ))^(2+β))):=by
        apply (word.compare 6 (Or.inr rfl) w _ t (le_max_left _ _) large p hp).trans
        apply mul_le_mul_of_nonneg_left _ G0
        apply (S w _ t (s1.trans (le_max_right _ _)) (by omega)).trans
        apply mul_le_mul_of_nonneg_left _ J0
        rw [←Real.mul_rpow ap.le (div_nonneg sp.le tp.le)]
        exact Real.rpow_le_rpow (by positivity) ratio e0
      have v:=sum_late_words p z (cropped_six large z) normed
      calc _ ≤ d6*(G*(J*(a^(2+β)*((s:ℝ)/(t:ℝ))^(2+β)))):=v
           _ = ((d6*G*J)*a^(2+β))*((s:ℝ)/(t:ℝ))^(2+β):=by ring
           _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ap.le _)) (by positivity)
    · have one:1≤a*((s:ℝ)/(t:ℝ)):=by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]
        dsimp only [a];exact_mod_cast (show t≤(N+1)*s by omega)
      have bound:=Real.one_le_rpow one e0
      rw [Real.mul_rpow ap.le (div_nonneg sp.le tp.le)] at bound
      exact (measureReal_le_one.trans bound).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.rpow_nonneg ap.le _) W1) (by positivity))

theorem window_from_nolin_minimum_start {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){N:ℕ}(N1:1≤N){ε G β:ℝ}(eps:ε<1/2)(word:HighStartWords N ε G)
    (b0:0<β)(b1:β<11/12){c η:ℝ}(hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨⟨U,U1,four⟩,⟨V,V0,six⟩⟩:=actual_arms_from_high_starts disks raw N1 word b0 b1
  obtain ⟨M,C,M0,Cp,control⟩:=square_russo_from_critical_disk hc he one U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp control four
  have keeps (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t:=(good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>four k kp p (keeps p k small) 0⟩,V,V0,
    fun z s t sp st p small=>six z s t sp st p (keeps p t small)⟩

#print axioms actual_arms_from_high_starts
#print axioms window_from_nolin_minimum_start
end KiwiLean.R404.Triangular.Nolin