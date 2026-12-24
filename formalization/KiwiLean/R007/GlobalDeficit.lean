import KiwiLean.R007.SideDeficit
/-! Globalize the same-size marked-switch comparison by disintegrating
the actual Boltzmann partition into its Durfee sides. Bad sides are
charged only once, not once per possible size or partition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def slice (E:Set DurfeeCode) (d:ℕ):Set DurfeeCode:={u|u.d=d}∩E
def allCuts (n:ℕ) (s:ℕ→ℕ):Set DurfeeCode:=atArea n ∩ {u|gapTests s u}

theorem sliced_event (q:Tilt) (n d:ℕ) (s:ℕ→ℕ):
    (boltzLaw q).real (slice (allCuts n s) d) =
      (sideLaw q).real {d}*(pairLaw q d).real (eventAt n d fun v=>gapTests s ⟨d,v.val⟩) := by
  let E:=slice (allCuts n s) d
  have pre:(DurfeeCode.mk d ⁻¹' E)=eventAt n d (fun v=>gapTests s ⟨d,v.val⟩):=by
    ext x;constructor
    · rintro ⟨_,ha,hp⟩;exact ⟨⟨⟨x,ha⟩,hp⟩,rfl⟩
    · rintro ⟨v,rfl⟩;exact ⟨rfl,v.val.property,v.property⟩
  change (boltzLaw q).real E=_
  rw [sideLaw_atom,measureReal_def,boltzLaw,Measure.smul_apply,smul_eq_mul,
    boltzWeight_slice q d E (fun _ h=>h.1),atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    pre,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofReal (normalizer_pos _).le,
    ENNReal.toReal_ofReal (sideWeight_pos _ _).le,div_eq_mul_inv]
  change _=_*(((pairLaw q d) _).toReal)
  ring

theorem sum_slices_le (q:Tilt) (E:Set DurfeeCode) (J:Finset ℕ):
    ∑d∈J,(boltzLaw q).real (slice E d)≤(boltzLaw q).real E:=by
  have D:PairwiseDisjoint (J:Set ℕ) (slice E):=by
    intro x _ y _ h
    apply Set.disjoint_left.mpr
    intro z zx zy
    exact h (zx.1.symm.trans zy.1)
  rw [←measureReal_biUnion_finset D (fun _ _=>MeasurableSet.of_discrete)]
  exact measureReal_mono (by intro x H;obtain ⟨d,hd⟩:=mem_iUnion.mp H
                             obtain ⟨_,h⟩:=mem_iUnion.mp hd; exact h.2)

theorem side_complement (q:Tilt) (J:Finset ℕ):
    (boltzLaw q).real {u|u.d∉J}=(sideLaw q).real {d|d∉J}:=by
  rw [measureReal_def,measureReal_def,sideLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

theorem cut_mass_global (q:Tilt) (E F:Set DurfeeCode) (J:Finset ℕ)
    (a e:ℝ) (ha:0≤a) (localCost:∀d∈J,(boltzLaw q).real (slice E d)-
      (boltzLaw q).real (slice F d)≤a*(boltzLaw q).real (slice E d)+e):
    (boltzLaw q).real E-(boltzLaw q).real F≤a*(boltzLaw q).real E+
      (sideLaw q).real {d|d∉J} + (J.card:ℝ)*e := by
  let μ:=boltzLaw q
  have cover:E⊆{u|u.d∉J} ∪ ⋃d∈J,slice E d:=by
    intro x hx;by_cases h:x.d∈J
    · exact Or.inr (mem_iUnion.mpr ⟨x.d,mem_iUnion.mpr ⟨h,rfl,hx⟩⟩)
    · exact Or.inl h
  have C:μ.real E≤(sideLaw q).real {d|d∉J}+∑d∈J,μ.real (slice E d):=by
    calc μ.real E ≤_ := (measureReal_mono cover).trans (measureReal_union_le _ _)
         _≤_:=by rw [side_complement];exact add_le_add (le_refl _) (measureReal_biUnion_finset_le J (slice E))
  have K:(∑d∈J,(μ.real (slice E d)-μ.real (slice F d)))≤∑d∈J,(a*μ.real (slice E d)+e):=
    sum_le_sum localCost
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at K
  linarith only [C,K,sum_slices_le q F J,mul_le_mul_of_nonneg_left (sum_slices_le q E J) ha]

/-- At every n and every modal side, sum the *literal* two event masses.
The hypotheses merely compare explicit scalar error terms, not any
partition or survival probability. -/
theorem finite_global_deficit (n D:ℕ) (hD:0<D) (u a e:ℝ) (hu:0≤u) (ha:0≤a) (he:0≤e)
    (J:Finset ℕ) (good:∀d∈J,0<d ∧ d≤2*D ∧ u+1≤(d:ℝ)/16 ∧
        32*(u+1)/(d:ℝ)≤a ∧ 34*Real.exp (-(u^2)/(2*((lateSites d).card:ℝ)/4))≤e):
    let q:=modeTilt D hD
    (boltzLaw q).real (allCuts n (fun _=>0))-(boltzLaw q).real (allCuts n id)≤
      a*(boltzLaw q).real (allCuts n (fun _=>0))+(sideLaw q).real {d|d∉J}+(J.card:ℝ)*e := by
  intro q
  apply cut_mass_global q _ _ J a e ha
  intro d hd
  obtain ⟨hp,top,small,rat,err⟩:=good d hd
  rw [sliced_event,sliced_event]
  let C:=(pairLaw q d).real (eventAt n d Prior)
  let G:=(pairLaw q d).real (eventAt n d (Robust 1))
  let s:=(sideLaw q).real {d}
  have eq:eventAt n d (fun v=>gapTests id ⟨d,v.val⟩)=eventAt n d (Robust 1):=by
    change eventAt n d (fun v=>gapTests id ⟨d,v.val⟩)=eventAt n d (fun v=>gapTests (fun k:ℕ=>1*k) ⟨d,v.val⟩)
    rw [show (fun k:ℕ=>1*k)=id by funext k;exact one_mul k]
  rw [eq]
  change s*C-s*G≤a*(s*C)+e
  have T:=actual_side_deficit (n:=n) hD hp top u hu small
  have K:C-G≤a*C+e:=T.trans (add_le_add (mul_le_mul_of_nonneg_right rat measureReal_nonneg) err)
  have V:=mul_le_mul_of_nonneg_left K (show 0≤s from measureReal_nonneg)
  have Z:=mul_le_mul_of_nonneg_right (show s≤1 from measureReal_le_one) he
  linarith only [V,Z]
#print axioms finite_global_deficit
end KiwiLean.R007.Switch
