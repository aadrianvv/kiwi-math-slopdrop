import KiwiLean.R007.ExactGenuineUniformStrip
/-! Global continuity estimate of genuine two-area late grid signs.
The cost of moving all signed early offsets and both exact-charge
targets depends on the maximum deterministic response, not the
number of cut tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal RealInnerProductSpace
variable {Ω I:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P][Fintype I][Nonempty I]
theorem wall_change_in_one_strip (x y:Ω→I→ℝ){ε C:ℝ}(e:∀w i,|x w i-y w i|≤ε)
    (strip:P.real {w|abs (⨅i,x w i)≤ε}≤C):
    |P.real {w|∀i,0≤x w i}-P.real {w|∀i,0≤y w i}|≤C:=by
  classical
  let A: Set Ω:={w|∀i,0≤x w i};let B:Set Ω:={w|∀i,0≤y w i};let S:Set Ω:={w|abs (⨅i,x w i)≤ε}
  have bd(w:Ω):BddBelow (range (x w)):=(Set.finite_range _).bddBelow
  have ab:A⊆B∪S:=by
    intro w hw;by_cases b:w∈B
    · exact Or.inl b
    · right;change |⨅i,x w i|≤ε
      have n:¬∀i,0≤y w i:=b
      obtain ⟨i,hi⟩:=not_forall.mp n
      have lo:0≤⨅i,x w i:=le_ciInf (show ∀j,0≤x w j from hw)
      have t:=ciInf_le (bd w) i
      rw [abs_of_nonneg lo]
      linarith only[t,(abs_le.mp (e w i)).2,lt_of_not_ge hi]
  have ba:B⊆A∪S:=by
    intro w hw;by_cases a:w∈A
    · exact Or.inl a
    · right;change |⨅i,x w i|≤ε
      have n:¬∀i,0≤x w i:=a
      obtain ⟨i,hi⟩:=not_forall.mp n
      have t:=ciInf_le (bd w) i
      have lo: -ε≤⨅i,x w i:=by apply le_ciInf;intro j;linarith only[(abs_le.mp (e w j)).1,show 0≤y w j from hw j]
      rw [abs_of_neg (t.trans_lt (lt_of_not_ge hi))];linarith
  have L: P.real A≤P.real B+P.real S:=(measureReal_mono ab).trans (measureReal_union_le _ _)
  have R: P.real B≤P.real A+P.real S:=(measureReal_mono ba).trans (measureReal_union_le _ _)
  change |P.real A-P.real B|≤C;change P.real S≤C at strip
  exact abs_le.mpr ⟨by linarith only[R,strip],by linarith only[L,strip]⟩

theorem two_pinned_wall_stability {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (s:I→Bool)(F:I→ℝ→ℝ)(fc:∀i,Continuous (F i)){α:ℝ}(pa:0<α)(fl:∀i y,y∈Icc a b→α≤F i y)
    (z z':Bool→ℝ)(d d':I→ℝ){ε:ℝ}(ep:0≤ε):
    let G:=truePin p h.le;let f:=fun i=>criterion p h.le (s i) (F i) (fc i)
    let κ:=‖freeWing (wing p h.le (fun _=>1) continuous_const)‖*(α/2)
    (∀i,|(d i+pinShift G z (f i))-(d' i+pinShift G z' (f i))|≤ε)→
    |P.real {w|∀i,0≤pinnedTest J G f z d w i}-
      P.real {w|∀i,0≤pinnedTest J G f z' d' w i}|≤2*ε/κ:=by
  intro G f κ e
  have S: P.real {w|abs (⨅i,pinnedTest J G f z d w i)≤ε}≤2*ε/κ:=by
    simpa only[sub_zero] using (true_two_area_uniform_strip p h J law s F fc pa fl z d 0 ep 0).2.1
  apply wall_change_in_one_strip _ _ _ S
  intro w i
  simpa only[pinnedTest,add_sub_add_left_eq_sub] using e i
#print axioms two_pinned_wall_stability
end KiwiLean.R007.BlockFourier.MacroBridge
