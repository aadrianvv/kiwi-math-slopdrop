import KiwiLean.R007.MarkFiberMass
import KiwiLean.R007.WingOccupation
/-! An actual side-and-size graphical/conjugate ratio comparison, with
all exceptional sets bounded under the unconditioned geometric wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

open Classical in
def lateSites (d:ℕ):Finset (Fin d):=Finset.univ.filter Late

theorem count_marks {d:ℕ} (x:Fin d→ℕ):count (lateSites d) x=(numberMarks x 1:ℝ) := by
  classical
  have E: ((lateSites d).filter (fun i=>x i≠0))=Finset.univ.filter (fun i=>Late i ∧ 1≤x i) := by
    ext i
    simp [lateSites,Nat.one_le_iff_ne_zero]
  have S(i:Fin d):occupied (x i)=(if x i≠0 then (1:ℝ) else 0):=by
    by_cases h:x i=0 <;> simp [occupied,h,Set.indicator]
  rw [count]
  simp_rw [S]
  rw [sum_boole,E]
  change _=((Nat.card {i:Fin d // Late i ∧ 1≤x i}):ℝ)
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

def doubleSubtype {α:Type*} (P Q:α→Prop):
    {v:{x:α // P x} // Q v.val}≃{x:α // P x ∧ Q x} where
  toFun z:=⟨z.val.val,z.val.property,z.property⟩
  invFun z:=⟨⟨z.val,z.property.1⟩,z.property.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem side_relative_estimate (q:Tilt) (n d lo hi:ℕ) (u:ℝ) (hu:0≤u)
    (loB:(lo:ℝ)≤center q (lateSites d)-u) (hiB:center q (lateSites d)+u≤hi):
    (lo:ℝ)*(pairLaw q d).real (eventAt n d Prior) ≤
      (hi:ℝ)*(pairLaw q d).real (eventAt n d (Robust 1))+
      ((lo:ℝ)+d)*(2*Real.exp (-(u^2)/(2*((lateSites d).card:ℝ)/4))) := by
  classical
  let μ:=pairLaw q d
  let L:=fun v:Fiber n d=>numberMarks v.val.1 1<lo
  let H:=fun v:Fiber n d=>hi<numberMarks v.val.2 1
  let bad:Set (Fin d→ℕ):={x|u≤|count (lateSites d) x-center q (lateSites d)|}
  have T:=wing_count_tail q (lateSites d) u hu
  have T1: μ.real (Prod.fst ⁻¹' bad)=(wingLaw q d).real bad:=by
    change ((wingLaw q d).prod (wingLaw q d)).real (Prod.fst ⁻¹' bad)=(wingLaw q d).real bad
    rw [measureReal_def,measureReal_def,←Measure.map_apply measurable_fst ((Set.to_countable bad).measurableSet),Measure.map_fst_prod]
    simp
  have T2: μ.real (Prod.snd ⁻¹' bad)=(wingLaw q d).real bad:=by
    change ((wingLaw q d).prod (wingLaw q d)).real (Prod.snd ⁻¹' bad)=(wingLaw q d).real bad
    rw [measureReal_def,measureReal_def,←Measure.map_apply measurable_snd ((Set.to_countable bad).measurableSet),Measure.map_snd_prod]
    simp
  have SL:eventAt n d (fun x=>Prior x ∧ L x)⊆Prod.fst ⁻¹' bad:=by
    rintro z ⟨x,rfl⟩
    change u≤|count (lateSites d) x.val.val.1-center q (lateSites d)|
    rw [count_marks]
    have K:(numberMarks x.val.val.1 1:ℝ)<lo:=by exact_mod_cast x.property.2
    exact (le_abs.mpr (Or.inr (by linarith only [loB,K])))
  have SH:eventAt n d (fun x=>Robust 1 x ∧ H x)⊆Prod.snd ⁻¹' bad:=by
    rintro z ⟨x,rfl⟩
    change u≤|count (lateSites d) x.val.val.2-center q (lateSites d)|
    rw [count_marks]
    have K:(hi:ℝ)<numberMarks x.val.val.2 1:=by exact_mod_cast x.property.2
    exact (le_abs.mpr (Or.inl (by linarith only [hiB,K])))
  have A: μ.real (eventAt n d (fun x=>Prior x ∧ L x))≤_ := (measureReal_mono SL).trans (T1.le.trans T)
  have B: μ.real (eventAt n d (fun x=>Robust 1 x ∧ H x))≤_ := (measureReal_mono SH).trans (T2.le.trans T)
  rw [eventAt_mass] at A B
  have R:=joint_fiber_estimate q n d 1 lo hi
  dsimp only at R
  rw [Nat.card_congr (doubleSubtype Prior L),Nat.card_congr (doubleSubtype (Robust 1) H)] at R
  exact R.trans (by nlinarith only [mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (α:=ℝ) lo),
                                    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (α:=ℝ) d)])
#print axioms side_relative_estimate
end KiwiLean.R007.Switch
