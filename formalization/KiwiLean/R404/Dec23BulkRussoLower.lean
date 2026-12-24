import KiwiLean.R404.Dec23SidesForcePivotal
import KiwiLean.R404.Dec23NolinFirstFailure
import KiwiLean.R404.Dec23NolinCharacteristicWindow

/-! Bulk lower half of Nolin's four-arm comparison: the actual areas of s²
distinct central sites are summed in Russo's exact finite Bernoulli formula.
The one lower-comparison input is for ordinary arms to the four assigned
sides, not for derivatives, for finite-size exit or for a correlation length.
Nolin, arXiv:0711.4948, Theorem 26 and §7.3 (comparison following (7.16)). -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

def centralBoard (s:ℕ):Finset Site:=
  Finset.Icc (s:ℤ) (2*(s:ℤ)-1) ×ˢ Finset.Icc (s:ℤ) (2*(s:ℤ)-1)

theorem centralBoard_card (s:ℕ):(centralBoard s).card=s^2:=by
  have E:(Finset.Icc (s:ℤ) (2*(s:ℤ)-1)).card=s:=by rw [Int.card_Icc];omega
  rw [centralBoard,Finset.card_product,E,pow_two]

theorem centralBoard_sum_lower {s:ℕ} (p:Icc (0:ℝ) 1) {A:ℝ}
    (xs:∀x∈centralBoard s,A≤rectPivotalProbability p (4*s) (4*s) x):
    let : Fintype (axisRectangle 0 0 (4*s) (4*s)) := (axisRectangle_finite 0 0 (4*s) (4*s)).fintype
    (s:ℝ)^2*A≤∑i:axisRectangle 0 0 (4*s) (4*s),rectPivotalProbability p (4*s) (4*s) i.val:=by
  let : Fintype (axisRectangle 0 0 (4*s) (4*s)) := (axisRectangle_finite 0 0 (4*s) (4*s)).fintype
  let X:=Finset.Icc (0:ℤ) (4*(s:ℤ))
  let board:=X ×ˢ X
  have mem (x:Site):x∈board ↔ x∈axisRectangle 0 0 (4*s) (4*s):=by
    simp [board,X,axisRectangle]
    change (0≤x.1 ∧ x.1≤4*(s:ℤ)) ∧ 0≤x.2 ∧ x.2≤4*(s:ℤ) ↔
      (0≤x.1 ∧ 0≤x.2) ∧ x.1≤4*(s:ℤ) ∧ x.2≤4*(s:ℤ)
    tauto
  have sub:centralBoard s ⊆ board:=by
    rintro ⟨i,j⟩ hh
    simp only [centralBoard,Finset.mem_product,Finset.mem_Icc] at hh
    simp only [board,X,Finset.mem_product,Finset.mem_Icc]
    omega
  change _≤∑i:axisRectangle 0 0 (4*s) (4*s),rectPivotalProbability p (4*s) (4*s) i.val
  rw [←Finset.sum_subtype board mem (rectPivotalProbability p (4*s) (4*s))]
  calc
    _ = ∑ _∈centralBoard s,A:=by simp [centralBoard_card]
    _ ≤ ∑x∈centralBoard s,rectPivotalProbability p (4*s) (4*s) x:=Finset.sum_le_sum xs
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>measureReal_nonneg)

def LandedLowerComparison (ε:ℝ):Prop:=∃b:ℝ,0<b ∧ ∀ᶠ s:ℕ in atTop,
  ∀q:Icc (0:ℝ) 1,0<(q:ℝ)→(q:ℝ)<(critical:ℝ)→NoEarlier ε q (4*s+1)→
    ∀x∈centralBoard s,b*weight critical alternatingFour 0 s ≤ (siteLaw q).real (landedSides (4*s) x)

/-- If no minority square has failed, the actual Bernoulli law has not
yet gained more than one unit of crossing probability. Every bulk landed
arm contributes at the intermediate homogeneous parameter supplied by
the exact mean-value formula. -/
theorem square_guard_pays_bulk {s:ℕ} (sp:0<s) {b ε:ℝ}
    (bound:∀q:Icc (0:ℝ) 1,0<(q:ℝ)→(q:ℝ)<(critical:ℝ)→NoEarlier ε q (4*s+1)→
      ∀x∈centralBoard s,b*weight critical alternatingFour 0 s ≤ (siteLaw q).real (landedSides (4*s) x))
    (p:Icc (0:ℝ) 1) (pc:p≠critical) (guard:NoEarlier ε p (4*s+1)):
    |(p:ℝ)-(critical:ℝ)| *((s:ℝ)^2*(b*weight critical alternatingFour 0 s))≤1:=by
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun z=>pc (Subtype.ext z)))
  have diff:(critical:ℝ)-(minority p:ℝ)=δ:=by rw [minority_formula];change 1/2-(1/2-δ)=δ;ring
  have strict:(minority p:ℝ)<(critical:ℝ):=by linarith
  obtain ⟨q,hq,E⟩:=rectRusso_ordered (4*s) (4*s) (minority p) critical strict
  have close:|(q:ℝ)-(critical:ℝ)|≤δ:=by
    rw [abs_of_neg (sub_neg.mpr hq.2)]
    linarith only [hq.1,diff]
  have q0:0<(q:ℝ):=(minority p).property.1.trans_lt hq.1
  have cost:=bound q q0 hq.2 (guard.shrink close le_rfl)
  have pay:=centralBoard_sum_lower q (fun x hx=>(cost x hx).trans (landed_probability_le_pivotal q (by omega:0<4*s) x))
  rw [diff] at E
  exact (mul_le_mul_of_nonneg_left pay dp.le).trans (by
    rw [←E]
    exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one)
    
#print axioms centralBoard_card
#print axioms square_guard_pays_bulk
end KiwiLean.R404.Triangular.Nolin
end
