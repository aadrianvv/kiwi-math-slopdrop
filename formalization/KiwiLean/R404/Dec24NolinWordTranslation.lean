import KiwiLean.R404.Dec24NolinCyclicSignature
import KiwiLean.R404.Dec24LengthCalibration
import KiwiLean.R404.TriangularArmTranslation
/-! Remove two quantifier-strengthenings from the Nolin six-word source:
the ordinary comparison can be at the origin alone and have its own
constant for each word. Translate every path together with its actual
cyclic-order key; then take a finite sum over the nonconstant words. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function Clock
open scoped ENNReal BigOperators

private theorem rim_add (z c x:Site)(t:ℕ):rimIndex (z+c) t (z+x)=rimIndex c t x:=by
  rcases z with ⟨i,j⟩;rcases c with ⟨a,b⟩;rcases x with ⟨u,v⟩
  simp [rimIndex]
private theorem landing_add (z c v b:Site)(t:ℕ):
    landingIndex (z+c) t (z+v) (z+b)=landingIndex c t v b := by
  unfold landingIndex
  rw [show (z+c)+(z+c)=(z+z)+(c+c) by abel,
      show (z+v)+(z+b)=(z+z)+(v+b) by abel,rim_add]

private def pullPath {c:Site}{r t:ℕ}{V:Set Site}(a:Site)(P:AxialPath c r t V):
    AxialPath (-a+c) r t ((fun u:Site=>a+u) ⁻¹' V) where
  enter:=-a+P.enter
  first:=-a+P.first
  last:=-a+P.last
  leave:=-a+P.leave
  entering:=by change a+(-a+P.enter)∈V;simpa only [add_neg_cancel_left] using P.entering
  leaving:=by change a+(-a+P.leave)∈V;simpa only [add_neg_cancel_left] using P.leaving
  entryLevel:=(latticeDist_add_left (-a) c P.enter).trans P.entryLevel
  exitLevel:=(latticeDist_add_left (-a) c P.leave).trans P.exitLevel
  entryStep:=(adjacent_add_left_iff _ _ _).mpr P.entryStep
  exitStep:=(adjacent_add_left_iff _ _ _).mpr P.exitStep
  traverse:=by
    apply P.traverse.add_left
    rintro u ⟨hu,lo,hi⟩
    change a+(-a+u)∈V ∧ r<latticeDist (-a+c) (-a+u) ∧ latticeDist (-a+c) (-a+u)<t
    rw [add_neg_cancel_left,latticeDist_add_left]
    exact ⟨hu,lo,hi⟩

private theorem cyclic_shift (a c:Site)(free:Bool)(r t:ℕ)(s:Fin 6→Bool):
    cyclicArmEvent free c r t s ⊆ shiftConfig a ⁻¹' cyclicArmEvent free (-a+c) r t s := by
  rintro ω ⟨V,P,sep,markers,order,k,col⟩
  let W:=fun i:Fin 6=>(fun x:Site=>a+x) ⁻¹' V i
  have membership (i:Fin 6)(x:Site):x∈W i∩axialInterior (-a+c) r t ↔ a+x∈V i∩axialInterior c r t := by
    change (a+x∈V i ∧ r<latticeDist (-a+c) x ∧ latticeDist (-a+c) x<t) ↔
      (a+x∈V i ∧ r<latticeDist c (a+x) ∧ latticeDist c (a+x)<t)
    have h:=latticeDist_add_left a (-a+c) x
    rw [add_neg_cancel_left] at h
    rw [h]
  refine ⟨W,fun i=>pullPath a (P i),?_,?_,?_,k,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun x hx hy=>Set.disjoint_left.mp (sep ne) ((membership i x).mp hx) ((membership j x).mp hy)
  · intro f i j ne
    exact Disjoint.preimage _ (markers f ne)
  · intro i j ij
    change landingIndex (-a+c) t (-a+(P i).last) (-a+(P i).leave) ≤
      landingIndex (-a+c) t (-a+(P j).last) (-a+(P j).leave)
    rw [landing_add,landing_add];exact order ij
  · intro i x hx
    exact col i (a+x) ((membership i x).mp hx)

theorem cyclic_probability_at_origin (p:Bias)(free:Bool)(c:Site)(r t:ℕ)(s:Fin 6→Bool):
    (siteLaw p).real (cyclicArmEvent free c r t s)=(siteLaw p).real (cyclicArmEvent free 0 r t s) := by
  have le (a z:Site): (siteLaw p).real (cyclicArmEvent free z r t s) ≤ (siteLaw p).real (cyclicArmEvent free (-a+z) r t s) := by
    have H:=measurePreserving_shiftConfig p a
    have raw:=Measure.le_map_apply (μ:=siteLaw p) H.measurable.aemeasurable (cyclicArmEvent free (-a+z) r t s)
    rw [H.map_eq] at raw
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono (cyclic_shift a z free r t s)).trans raw)
  exact le_antisymm (by simpa only [neg_add_cancel] using le c c) (by simpa only [neg_neg,add_zero] using le (-c) 0)

theorem uniform_cyclic_comparison_from_origin (L:Bias→ℕ)(free:Bool)(admissible:Bias→Prop)
    (comparison:∀ s:{s:Fin 6→Bool//polyWord s},∃ K:ℝ,0≤K ∧
       ∀ (p:Bias)(r t:ℕ),admissible p→(1 ≤ r) → (r + 1 < t) → embeddedWindow p L t →
       (siteLaw p).real (cyclicArmEvent free 0 r t s.val) ≤ K*(siteLaw KiwiLean.R398.Arm.critical).real (cyclicArmEvent free 0 r t s.val)) :
    ∃ K:ℝ,0≤K ∧ ∀ (p:Bias)(c:Site)(r t:ℕ),admissible p→(1 ≤ r) → (r + 1 < t) → embeddedWindow p L t→
       ∀ s:{s:Fin 6→Bool//polyWord s},(siteLaw p).real (cyclicArmEvent free c r t s.val) ≤
         K*(siteLaw KiwiLean.R398.Arm.critical).real (cyclicArmEvent free c r t s.val) := by
  classical
  letI : Fintype {s:Fin 6→Bool//polyWord s}:=Fintype.ofFinite _
  choose K pos bound using comparison
  refine ⟨∑ s,K s,Finset.sum_nonneg (fun s _=>pos s),?_⟩
  intro p c r t good inner outer win s
  rw [cyclic_probability_at_origin p free c,cyclic_probability_at_origin KiwiLean.R398.Arm.critical free c]
  exact (bound s p r t good inner outer win).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _=>pos i) (Finset.mem_univ s)) measureReal_nonneg)
#print axioms cyclic_probability_at_origin
#print axioms uniform_cyclic_comparison_from_origin
end KiwiLean.R404.Triangular.OrdinaryArms
