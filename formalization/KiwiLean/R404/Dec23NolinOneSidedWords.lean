import KiwiLean.R404.Dec23FourSixPhysicalOrders
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularHiddenMasks
/-! The Nolin word estimates need be known only for
0<p<1/2. Their positive-bias companions and both deterministic
endpoints are consequences of the actual product law, not separate
inputs. The cutoff is the true first failure in the minority color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398 KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def oppositeWord {j:ℕ}(w:MixedWord j):MixedWord j:=
  ⟨fun i=>!(w.val i), by obtain ⟨i,h⟩:=w.property.2;exact ⟨i,by change (!(w.val i))=true;rw [h];rfl⟩,
    by obtain ⟨i,h⟩:=w.property.1;exact ⟨i,by change (!(w.val i))=false;rw [h];rfl⟩⟩
theorem opposite_twice {j:ℕ}(w:MixedWord j):oppositeWord (oppositeWord w)=w:=by
  apply Subtype.ext;funext i;exact Bool.not_not _

private theorem flip_relaxed {j s t:ℕ}{w:MixedWord j}{ω:Config}(H:ω∈relaxedEvent w s t):
    flipColors ω∈relaxedEvent (oppositeWord w) s t:=by
  obtain ⟨H⟩:=H
  refine ⟨⟨H.rot,H.cyclic,H.a,H.x,H.y,H.b,H.first,H.last,H.order,H.path,H.simple,H.disjoint,?_⟩⟩
  intro i x mem
  obtain ⟨lo,hi,col⟩:=H.colored i x mem
  exact ⟨lo,hi,congrArg Bool.not col⟩

theorem reflected_word_probability (p:Icc (0:ℝ) 1){j:ℕ}(w:MixedWord j)(s t:ℕ):
    weight (unitInterval.symm p) w s t=weight p (oppositeWord w) s t:=by
  unfold weight
  rw [←(Pivotal.measurePreserving_flipColors p).measureReal_preimage (relaxed_measurable w s t).nullMeasurableSet]
  apply congrArg (siteLaw p).real
  ext ω
  constructor
  · intro h
    have H:=flip_relaxed (show flipColors ω∈relaxedEvent w s t from h)
    have invol:flipColors (flipColors ω)=ω:=by funext x;exact Bool.not_not _
    rwa [invol] at H
  · intro h
    change flipColors ω∈relaxedEvent w s t
    simpa only [opposite_twice] using flip_relaxed h

theorem zero_law_mixed (p:Icc (0:ℝ) 1)(zero:(p:ℝ)=0){j:ℕ}(w:MixedWord j)(s t:ℕ):
    weight p w s t=0:=by
  have none:(siteLaw p) (⋃z:Site,{ω:Config|ω z=true})=0:=measure_iUnion_null (fun z=>
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ((open_site_mass p z).trans zero))
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  apply measure_mono_null _ none
  rintro ω ⟨H⟩
  obtain ⟨k,white⟩:=w.property.1
  let i:=H.rot.symm k
  have c:= (H.colored i (H.x i) (H.path i).start_mem_support).2.2
  exact mem_iUnion.mpr ⟨H.x i,by
    change ω (H.x i)=true
    simpa only [i,H.rot.apply_symm_apply,white] using c⟩

theorem first_range_reflect (ε:ℝ)(p:Icc (0:ℝ) 1)(t:ℕ):
    (t:WithTop ℕ)≤firstSquareLength ε (unitInterval.symm p) ↔ (t:WithTop ℕ)≤firstSquareLength ε p:=by
  rw [←noEarlier_iff_le_firstSquare,←noEarlier_iff_le_firstSquare]
  simp only [NoEarlier,below,minority,unitInterval.symm_symm,min_comm (unitInterval.symm p) p]

def SubcriticalWord (ε:ℝ){j:ℕ}(w:MixedWord j):Prop:=
  ∃N:ℕ,∃G:ℝ,∀(s t:ℕ),N≤s→s+1<t→∀p:Icc (0:ℝ) 1,0<(p:ℝ)→(p:ℝ)<1/2→
    (t:WithTop ℕ)≤firstSquareLength ε p→weight p w s t≤G*weight critical w s t

theorem two_biases_from_one {ε:ℝ}{j:ℕ}(w:MixedWord j)(sub:SubcriticalWord ε w)
    (opp:SubcriticalWord ε (oppositeWord w)):QualifiedWord ε w:=by
  obtain ⟨N,G,h⟩:=sub
  obtain ⟨M,F,g⟩:=opp
  let C:=max 1 (max G F)
  have C0:0≤C:=zero_le_one.trans (le_max_left _ _)
  have Gc:G≤C:=(le_max_left G F).trans (le_max_right _ _)
  have Fc:F≤C:=(le_max_right G F).trans (le_max_right _ _)
  refine ⟨max N M,C,?_⟩
  intro s t start sep p noncrit inRange
  have neq:(p:ℝ)≠1/2:=fun e=>noncrit (Subtype.ext e)
  by_cases low:(p:ℝ)<1/2
  · rcases p.property.1.eq_or_lt with hz|pos
    · rw [zero_law_mixed p hz.symm];exact mul_nonneg C0 measureReal_nonneg
    exact (h s t ((le_max_left N M).trans start) sep p pos low inRange).trans
      (mul_le_mul_of_nonneg_right Gc measureReal_nonneg)
  · let q:=unitInterval.symm p
    have rev:weight p w s t=weight q (oppositeWord w) s t:=by
      simpa only [q,unitInterval.symm_symm] using reflected_word_probability q w s t
    rw [rev]
    rcases q.property.1.eq_or_lt with hz|pos
    · rw [zero_law_mixed q hz.symm];exact mul_nonneg C0 measureReal_nonneg
    have qlo:(q:ℝ)<1/2:=by
      change 1-(p:ℝ)<1/2;linarith only [lt_of_le_of_ne (le_of_not_gt low) neq.symm]
    have fair:unitInterval.symm critical=critical:=by apply Subtype.ext;norm_num [critical,unitInterval.symm]
    have same:weight critical (oppositeWord w) s t=weight critical w s t:=by
      rw [←reflected_word_probability,fair]
    have upper:=g s t ((le_max_right N M).trans start) sep q pos qlo ((first_range_reflect ε p t).2 inRange)
    rw [same] at upper
    exact upper.trans (mul_le_mul_of_nonneg_right Fc measureReal_nonneg)

#print axioms reflected_word_probability
#print axioms zero_law_mixed
#print axioms two_biases_from_one
end KiwiLean.R404.Triangular.Nolin