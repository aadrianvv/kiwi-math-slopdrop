import KiwiLean.R404.Dec23NolinCriticalEstimates

/-! No direct comparison on an arbitrary Euclidean discretization is needed.
The window is deduced from the ordinary characteristic-length product and
the below-length comparison for Nolin's literal cyclic rhombus crossings.
The microscopic alternating four-arm probability in the product uses
inner radius ZERO (the central hexagon is uncolored). -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def alternatingFour : MixedWord 4 := ⟨![true,false,true,false],⟨0,rfl⟩,⟨1,rfl⟩⟩

structure NearLength (L:Icc (0:ℝ) 1→ℕ) (u₀ a G:ℝ) : Prop where
  neighborhood:0<u₀
  cost:1≤G
  lower:0<a
  characteristic:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u₀ →
    3≤L p ∧ a≤|(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p)
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),1≤s → s+1<t →
    ∀p:Icc (0:ℝ) 1, p≠critical → |(p:ℝ)-(critical:ℝ)|≤u₀ → t≤L p →
    weight p w s t≤G*weight critical w s t

theorem calibrated_subwindow {L:Icc (0:ℝ) 1→ℕ} {u₀ a G K:ℝ}
    (raw:NearLength L u₀ a G) (K1:1≤K)
    (four:∀t:ℕ,1≤t→weight critical alternatingFour 0 t*(t:ℝ)^(5/4:ℝ)≤K) :
    ∃e:ℝ,0<e ∧ ∀(t:ℕ),1≤t → ∀p:Icc (0:ℝ) 1, p≠critical →
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      |(p:ℝ)-(critical:ℝ)|≤u₀ ∧ t≤L p := by
  let e:=min u₀ (a/(2*K))
  have Kp:=zero_lt_one.trans_le K1
  refine ⟨e,lt_min raw.neighborhood (div_pos raw.lower (by positivity)),?_⟩
  intro t t1 p ne small
  let u:=|(p:ℝ)-(critical:ℝ)|
  have u0:0≤u:=abs_nonneg _
  have small':u*(t:ℝ)^(3/4:ℝ)≤e:=small
  have t1':(1:ℝ)≤t:=by exact_mod_cast t1
  have nb:u≤u₀ := (le_mul_of_one_le_right u0 (Real.one_le_rpow t1' (by norm_num))).trans
    (small'.trans (min_le_left _ _))
  obtain ⟨Lp,law⟩:=raw.characteristic p ne nb
  refine ⟨nb,?_⟩
  have lp:0<(L p:ℝ):=by exact_mod_cast (show 0<L p by omega)
  have f:=four (L p) (by omega)
  have split:(L p:ℝ)^(5/4:ℝ)*(L p:ℝ)^(3/4:ℝ)=(L p:ℝ)^2:=by
    rw [←Real.rpow_add lp,show (5/4:ℝ)+3/4=2 by norm_num];norm_num
  have bound:a≤K*(u*(L p:ℝ)^(3/4:ℝ)) := by
    calc a ≤ u*(L p:ℝ)^2*weight critical alternatingFour 0 (L p) := law
         _ = (weight critical alternatingFour 0 (L p)*(L p:ℝ)^(5/4:ℝ))*(u*(L p:ℝ)^(3/4:ℝ)) := by rw [←split];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right f (by positivity)
  by_contra ht
  have gap:(L p:ℝ)≤t:=by exact_mod_cast (lt_of_not_ge ht).le
  have chain:=bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow lp.le gap (by norm_num : (0:ℝ)≤3/4)) u0) Kp.le)
  have upper: (u*(t:ℝ)^(3/4:ℝ))*(2*K)≤a :=
    (le_div_iff₀ (by positivity)).mp (small'.trans (min_le_right _ _))
  linarith only [chain,upper,raw.lower]

private theorem cover4 {t:ℕ} (st:1+1<t) :
    {ω|Pivotal.FourBox ω 0 t} ⊆ shiftConfig 0 ⁻¹' (⋃w:MixedWord 4,relaxedEvent w 1 t) := by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm st
    (Pivotal.pivotalColors ω) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem cover6 (z:Site) {s t:ℕ} (st:s+1<t) :
    {ω|AnnularShortcutSixArms ω z s t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w s t) := by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm st
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem union_bound {j s t:ℕ} {A:Set Config} (p:Icc (0:ℝ) 1) (z:Site)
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

theorem windows_from_two_papers {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:NearLength L u₀ a G) :
    ∃e:ℝ,0<e ∧ (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|Pivotal.FourBox ω 0 t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)) := by
  obtain ⟨K,K1,F⟩:=critical_four_words disks powers
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  obtain ⟨e,ep,usable⟩:=calibrated_subwindow raw K1 (F alternatingFour 0 · (by decide))
  have Gp:=zero_lt_one.trans_le raw.cost
  have comp {j s t:ℕ} (ok:j=4 ∨ j=6) (sp:1≤s) (wide:s+1<t) (w:MixedWord j)
      (p:Icc (0:ℝ) 1) (near:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e) :
      weight p w s t≤G*weight critical w s t := by
    by_cases pc:p=critical
    · subst p;exact le_mul_of_one_le_left measureReal_nonneg raw.cost
    obtain ⟨a1,a2⟩:=usable t (by omega) p pc near
    exact raw.compare j ok w s t sp wide p pc a1 a2
  classical
  let c₄:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let c₆:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  refine ⟨e,ep,?_,?_⟩
  · let U:=max (2^(5/4:ℝ)) (c₄*G*K)
    refine ⟨U,(Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num)).trans (le_max_left _ _),?_⟩
    intro t t1 p near
    have tp:0<(t:ℝ):=by exact_mod_cast t1
    by_cases wide:1+1<t
    · have h(w:MixedWord 4):weight p w 1 t≤G*(K*(t:ℝ)^(-(5/4:ℝ))) := by
        apply (comp (Or.inl rfl) (by decide) wide w p near).trans
        apply mul_le_mul_of_nonneg_left _ Gp.le
        rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
        exact F w 1 t le_rfl t1
      have b:=union_bound p 0 (cover4 wide) h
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
        (comp (Or.inr rfl) s1 wide w p near).trans (mul_le_mul_of_nonneg_left (S w s t s1 st) Gp.le)
      have b:=union_bound p z (cover6 z wide) h
      exact b.trans ((by ring : c₆*(G*(J*((s:ℝ)/(t:ℝ))^(2+β)))=(c₆*G*J)*((s:ℝ)/(t:ℝ))^(2+β)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · have low:(1:ℝ)≤2*((s:ℝ)/(t:ℝ)) := by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]; exact_mod_cast (show t≤2*s by omega)
      have main:=Real.one_le_rpow low ex
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (div_nonneg sp.le tp.le)] at main
      exact (measureReal_le_one.trans main).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

#print axioms calibrated_subwindow
#print axioms windows_from_two_papers
end KiwiLean.R404.Triangular.Nolin
