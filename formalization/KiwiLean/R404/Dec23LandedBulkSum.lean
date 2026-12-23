import KiwiLean.R404.Dec23FourLandingsPivotal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Genuine count of bulk sites in an actual finite-square pivotal sum.
The supplied lower bound concerns explicitly landed opposite-side spokes,
not a derivative, a correlation length or a postulated sum. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology BigOperators

/-- Distinct actual sites in the middle half of the 4m by 4m rhombus. -/
def island (m:ℕ) : Fin m × Fin m ↪ axisRectangle 0 0 (4*m) (4*m) where
  toFun i := ⟨((m:ℤ)+i.1.val,(m:ℤ)+i.2.val),by
    obtain ⟨i,j⟩:=i
    change (0≤(m:ℤ)+i.val ∧ (m:ℤ)+i.val ≤ 0+((4*m:ℕ):ℤ)) ∧
      (0≤(m:ℤ)+j.val ∧ (m:ℤ)+j.val ≤ 0+((4*m:ℕ):ℤ))
    have ih:=i.isLt
    have jh:=j.isLt
    push_cast
    omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have e:=congrArg Subtype.val h
    change ((m:ℤ)+i.val,(m:ℤ)+j.val)=((m:ℤ)+k.val,(m:ℤ)+l.val) at e
    have h1:=congrArg Prod.fst e
    have h2:=congrArg Prod.snd e
    simp only [add_right_inj,Nat.cast_inj] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem landed_sum_lower (p:Icc (0:ℝ) 1) {m:ℕ}(hm:0<m){b:ℝ}
    (h:∀i:Fin m×Fin m,b*(m:ℝ)^(-(5/4:ℝ)) ≤ (siteLaw p).real (landed (4*m) ((island m i).val))) :
    let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
    b*(m:ℝ)^(3/4:ℝ) ≤ ∑ j : axisRectangle 0 0 (4*m) (4*m), (siteLaw p).real {ω|pivotalRect (4*m) (4*m) j.val ω} := by
  let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
  let f (j : axisRectangle 0 0 (4*m) (4*m)) := (siteLaw p).real {ω|pivotalRect (4*m) (4*m) j.val ω}
  have lo (i:Fin m×Fin m):b*(m:ℝ)^(-(5/4:ℝ))≤f (island m i):=(h i).trans
    (measureReal_mono (four_landings_make_pivotal (by omega : 0<4*m) _) (measure_ne_top _ _))
  have sp:0<(m:ℝ):=by exact_mod_cast hm
  have pow:(m:ℝ)^2*(m:ℝ)^(-(5/4:ℝ))=(m:ℝ)^(3/4:ℝ):=by
    rw [← Real.rpow_natCast (m:ℝ) 2,← Real.rpow_add sp]
    norm_num
  calc b*(m:ℝ)^(3/4:ℝ) = ∑ _i:Fin m×Fin m,b*(m:ℝ)^(-(5/4:ℝ)) := by
         simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
         rw [←pow];ring
       _ ≤ ∑ i:Fin m×Fin m,f (island m i) := Finset.sum_le_sum (fun i _=>lo i)
       _ = ∑ j∈Finset.univ.map (island m),f j := (Finset.sum_map _ _ _).symm
       _ ≤ ∑ j,f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _=>measureReal_nonneg)
#print axioms landed_sum_lower
end KiwiLean.R404.Triangular.Nolin