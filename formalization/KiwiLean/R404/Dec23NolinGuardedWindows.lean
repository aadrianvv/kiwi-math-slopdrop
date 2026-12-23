import KiwiLean.R404.Dec23NolinFirstFailure
import KiwiLean.R404.Dec23NolinCharacteristicWindow
/-! Critical disk bounds + Nolin's below-length comparison for ordinary
cyclic words yield the physical four/six estimates *up to the first
actual minority square*. This is not a hypothesis about δr^(3/4). -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

structure BelowLengthWords (ε G:ℝ):Prop where
  cost:1≤G
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),1≤s → s+1<t →
    ∀p:Icc (0:ℝ) 1, NoEarlier ε p t → weight p w s t≤G*weight critical w s t

private theorem guard_cover4 (z:Site) {t:ℕ} (st:1+1<t) :
    {ω|Pivotal.FourBox ω z t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 4,relaxedEvent w 1 t) := by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm st
    (Pivotal.pivotalColors ω) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem guard_cover6 (z:Site) {s t:ℕ} (st:s+1<t) :
    {ω|AnnularShortcutSixArms ω z s t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w s t) := by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm st
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem guard_union {j s t:ℕ} {A:Set Config} (p:Icc (0:ℝ) 1) (z:Site)
    (cover:A ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t))
    {b:ℝ} (B:∀w:MixedWord j,weight p w s t≤b) :
    (siteLaw p).real A≤(Fintype.card (MixedWord j):ℝ)*b := by
  classical
  calc (siteLaw p).real A ≤ (siteLaw p).real (shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)) :=
         measureReal_mono cover (measure_ne_top _ _)
       _ = (siteLaw p).real (⋃w:MixedWord j,relaxedEvent w s t) :=
         PhysicalArm.prob_preimage p z (MeasurableSet.iUnion (fun w=>relaxed_measurable w s t))
       _ ≤ ∑w:MixedWord j,weight p w s t := measureReal_iUnion_fintype_le _
       _ ≤ ∑_:MixedWord j,b := Finset.sum_le_sum (fun w _=>B w)
       _ = _ := by simp

theorem arms_before_first_bad {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ} (raw:BelowLengthWords ε G) :
    (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t → ∀p:Icc (0:ℝ) 1,
      NoEarlier ε p t → ∀x:Site,(siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      NoEarlier ε p t → (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)) := by
  obtain ⟨K,K1,F⟩:=critical_four_words disks powers
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  have Gp:=zero_lt_one.trans_le raw.cost
  classical
  let c₄:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let c₆:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  refine ⟨?_,?_⟩
  · let U:=max (2^(5/4:ℝ)) (c₄*G*K)
    refine ⟨U,(Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num)).trans (le_max_left _ _),?_⟩
    intro t t1 p near x
    have tp:0<(t:ℝ):=by exact_mod_cast t1
    by_cases wide:1+1<t
    · have h(w:MixedWord 4):weight p w 1 t≤G*(K*(t:ℝ)^(-(5/4:ℝ))) := by
        apply (raw.compare 4 (Or.inl rfl) w 1 t (by decide) wide p near).trans
        apply mul_le_mul_of_nonneg_left _ Gp.le
        rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
        exact F w 1 t le_rfl t1
      have b:=guard_union p x (guard_cover4 x wide) h
      exact b.trans ((by ring : c₄*(G*(K*(t:ℝ)^(-(5/4:ℝ))))=(c₄*G*K)*(t:ℝ)^(-(5/4:ℝ))).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
      refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
      exact (Real.rpow_le_rpow tp.le (by exact_mod_cast (show t≤2 by omega)) (by norm_num)).trans (le_max_left _ _)
  · let V:=max (2^(2+β)) (c₆*G*J)
    refine ⟨V,(Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _).trans (le_max_left _ _),?_⟩
    intro z s t s1 st p near
    have sp:0<(s:ℝ):=by exact_mod_cast s1
    have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
    have ex:0≤2+β:=by linarith only [powers.beta_pos]
    by_cases wide:s+1<t
    · have h(w:MixedWord 6):weight p w s t≤G*(J*((s:ℝ)/(t:ℝ))^(2+β)) :=
        (raw.compare 6 (Or.inr rfl) w s t s1 wide p near).trans (mul_le_mul_of_nonneg_left (S w s t s1 st) Gp.le)
      have b:=guard_union p z (guard_cover6 z wide) h
      exact b.trans ((by ring : c₆*(G*(J*((s:ℝ)/(t:ℝ))^(2+β)))=(c₆*G*J)*((s:ℝ)/(t:ℝ))^(2+β)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · have low:(1:ℝ)≤2*((s:ℝ)/(t:ℝ)) := by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]; exact_mod_cast (show t≤2*s by omega)
      have main:=Real.one_le_rpow low ex
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (div_nonneg sp.le tp.le)] at main
      exact (measureReal_le_one.trans main).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

#print axioms arms_before_first_bad
end KiwiLean.R404.Triangular.Nolin
