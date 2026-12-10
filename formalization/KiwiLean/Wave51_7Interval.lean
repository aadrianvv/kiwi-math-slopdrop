module

public import KiwiLean.Wave51_7
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-! The explicit floor colouring and the exact interval threshold. -/
@[expose] public section
namespace KiwiLean.Wave51_7

/-- The prior 40-entry word from Aragão–Chapman–Ortega–Souza, indexed from zero. -/
def lowerWordColour (a : Fin 40) : Fin 4 :=
  ([0,1,1,0,2,2,0,2,2,0,1,1,0,3,3,0,3,3,0,1,
    1,0,3,3,0,3,3,0,1,1,0,2,2,0,2,2,0,1,1,0] : List (Fin 4)).getD a.val 0

set_option maxRecDepth 10000 in
/-- On one-based indices the word excludes both `x+y=z` and `x+y+1=z`. -/
theorem lower_word_avoids :
    ∀ a b : Fin 40, ∀ δ : Fin 2, ∀ h : a.val+b.val+1+δ.val < 40,
      lowerWordColour a = lowerWordColour b →
      lowerWordColour a ≠ lowerWordColour ⟨a.val+b.val+1+δ.val,h⟩ := by
  decide +kernel

/-- Read the word by flooring a real point and subtracting one from the
one-based index. The fallback lies outside the required domain. -/
noncomputable def floorColour (x : ℝ) : Fin 4 :=
  let a := (⌊x⌋ : ℤ).toNat-1
  if h : a < 40 then lowerWordColour ⟨a,h⟩ else 0

private theorem floor_range {x : ℝ} (hx : 1 ≤ x) (ht : x < 41) :
    1 ≤ (⌊x⌋ : ℤ) ∧ (⌊x⌋ : ℤ) < 41 :=
  ⟨Int.le_floor.mpr (by exact_mod_cast hx),Int.floor_lt.mpr (by exact_mod_cast ht)⟩

/-- The floor colouring is Schur-free throughout the half-open interval
`[1,41)`, including equations with coincident summands. -/
theorem floor_colour_avoids {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : x+y < 41)
    (h : floorColour x = floorColour y) : floorColour x ≠ floorColour (x+y) := by
  have bx := floor_range hx (by linarith : x < 41)
  have by' := floor_range hy (by linarith : y < 41)
  have bz := floor_range (by linarith : 1 ≤ x+y) hs
  let a : Fin 40 := ⟨(⌊x⌋ : ℤ).toNat-1,by omega⟩
  let b : Fin 40 := ⟨(⌊y⌋ : ℤ).toNat-1,by omega⟩
  let c : Fin 40 := ⟨(⌊x+y⌋ : ℤ).toNat-1,by omega⟩
  have colourA : floorColour x = lowerWordColour a := dite_eq_left a.isLt
  have colourB : floorColour y = lowerWordColour b := dite_eq_left b.isLt
  have colourC : floorColour (x+y) = lowerWordColour c := dite_eq_left c.isLt
  rw [colourA,colourB] at h
  rw [colourA,colourC]
  have lo := Int.le_floor_add x y
  have hi := Int.le_floor_add_floor x y
  have idx : ∃ δ : Fin 2, c.val = a.val+b.val+1+δ.val := by
    have hcases : c.val = a.val+b.val+1 ∨ c.val = a.val+b.val+2 := by
      dsimp [a,b,c]
      omega
    rcases hcases with h₀ | h₁
    · exact ⟨0,h₀⟩
    · exact ⟨1,by omega⟩
  obtain ⟨δ,hδ⟩ := idx
  have hc : a.val+b.val+1+δ.val < 40 := hδ ▸ c.isLt
  have eq : c = ⟨a.val+b.val+1+δ.val,hc⟩ := Fin.ext hδ
  rw [eq]
  exact lower_word_avoids a b δ hc h

/-- Every arbitrary `r`-colouring of the closed real interval `[1,T]` has
a monochromatic `x+y=z`. All three points are in the interval. -/
def IntervalSchurProperty (r : ℕ) (T : ℝ) : Prop :=
  ∀ colour : Set.Icc (1:ℝ) T → Fin r, ∃ x y z : Set.Icc (1:ℝ) T,
    x.val+y.val=z.val ∧ colour x=colour y ∧ colour x=colour z

/-- The source convention takes the infimum over all real upper endpoints. -/
noncomputable def intervalSchurNumber (r : ℕ) : ℝ :=
  sInf {T : ℝ | IntervalSchurProperty r T}

/-- Restrict the half-open lower colouring to any smaller closed interval. -/
theorem interval_lower_four {T : ℝ} (ht : T < 41) : ¬ IntervalSchurProperty 4 T := by
  intro h
  obtain ⟨x,y,z,hz,hxy,hxz⟩ := h (fun u => floorColour u.val)
  apply floor_colour_avoids x.property.1 y.property.1
    (hz.symm ▸ z.property.2.trans_lt ht) hxy
  exact hz.symm ▸ hxz

/-- The existing quarter-grid obstruction gives the upper bound for every
larger closed interval, for arbitrary colourings of that interval. -/
theorem interval_upper_four
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color)
    {T : ℝ} (ht : 41 ≤ T) : IntervalSchurProperty 4 T := by
  classical
  intro colour
  let extension (x : ℝ) : Fin 4 :=
    if h : x∈Set.Icc (1:ℝ) T then colour ⟨x,h⟩ else 0
  by_contra h
  apply real_obstruction_of_quarter_obstruction certificate
  refine ⟨extension,?_⟩
  intro x y hx hy hxy hsame hsum
  have hX : x∈Set.Icc (1:ℝ) T := ⟨hx,by linarith⟩
  have hY : y∈Set.Icc (1:ℝ) T := ⟨hy,by linarith⟩
  have hZ : x+y∈Set.Icc (1:ℝ) T := ⟨by linarith,hxy.trans ht⟩
  apply h
  refine ⟨⟨x,hX⟩,⟨y,hY⟩,⟨x+y,hZ⟩,rfl,?_,?_⟩
  · simpa only [extension,dite_eq_left hX,dite_eq_left hY] using hsame
  · simpa only [extension,dite_eq_left hX,dite_eq_left hZ] using hsum

/-- Exact success set for the continuous four-colour problem. -/
theorem interval_schur_property_four
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) (T : ℝ) :
    IntervalSchurProperty 4 T ↔ 41 ≤ T :=
  ⟨fun h => le_of_not_gt (fun ht => interval_lower_four ht h),interval_upper_four certificate⟩

/-- Exact threshold, with the quarter-grid exclusion as the finite premise. -/
theorem interval_schur_number_four
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    intervalSchurNumber 4 = 41 := by
  refine IsLeast.csInf_eq ?_
  refine ⟨interval_upper_four certificate le_rfl,?_⟩
  intro T hT
  exact (interval_schur_property_four certificate T).mp hT

/-- The one-based integer interval from the source's discrete convention. -/
abbrev IntegerSchurPoint (N : ℕ) := Set.Icc (1:ℕ) N

def IntegerSchurProperty (r N : ℕ) : Prop :=
  ∀ colour : IntegerSchurPoint N → Fin r, ∃ x y z : IntegerSchurPoint N,
    x.val+y.val=z.val ∧ colour x=colour y ∧ colour x=colour z

noncomputable def integerSchurNumber (r : ℕ) : ℕ :=
  sInf {N : ℕ | IntegerSchurProperty r N}

/-- The bundled integer witness, indexed from zero. -/
def integerWordColour (a : Fin 44) : Fin 4 :=
  ([0,1,0,2,0,2,1,1,3,3,3,3,2,3,0,3,0,1,0,2,1,2,
    2,1,2,0,1,0,3,2,3,2,1,3,3,3,1,1,2,0,2,0,1,0] : List (Fin 4)).getD a.val 0

set_option maxRecDepth 10000 in
theorem integer_word_avoids :
    ∀ a b : Fin 44, ∀ h : a.val+b.val+1 < 44,
      integerWordColour a = integerWordColour b →
      integerWordColour a ≠ integerWordColour ⟨a.val+b.val+1,h⟩ := by
  decide +kernel

/-- The integer witness remains valid on every smaller integer interval. -/
theorem integer_lower_four {N : ℕ} (hN : N < 45) : ¬ IntegerSchurProperty 4 N := by
  let index (x : IntegerSchurPoint N) : Fin 44 := ⟨x.val-1,by have := x.property.2; omega⟩
  intro h
  obtain ⟨x,y,z,hz,hxy,hxz⟩ := h (fun u => integerWordColour (index u))
  have eq : (index z).val = (index x).val+(index y).val+1 := by
    have hx := x.property.1
    have hy := y.property.1
    change z.val-1 = (x.val-1)+(y.val-1)+1
    omega
  have hsum : (index x).val+(index y).val+1 < 44 := eq ▸ (index z).isLt
  have hz' : index z = ⟨(index x).val+(index y).val+1,hsum⟩ := Fin.ext eq
  exact integer_word_avoids (index x) (index y) hsum hxy (hz' ▸ hxz)

private theorem integer_upper_four_164
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    IntegerSchurProperty 4 164 := by
  classical
  intro colour
  let includePoint (a : QuarterPoint) : IntegerSchurPoint 164 :=
    ⟨a.val,⟨(show 1 ≤ 4 by decide).trans a.property.1,a.property.2⟩⟩
  by_contra h
  apply certificate
  refine ⟨colour ∘ includePoint,?_⟩
  intro a b hsum hab hcol
  exact h ⟨includePoint a,includePoint b,
    includePoint ⟨a.val+b.val,⟨by have := a.property.1; omega,hsum⟩⟩,rfl,hab,hcol⟩

/-- The discrete lower bound needed for the strict comparison. -/
theorem integer_schur_number_four_lower
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    45 ≤ integerSchurNumber 4 := by
  have succeeds : IntegerSchurProperty 4 (integerSchurNumber 4) :=
    Nat.sInf_mem (⟨164,integer_upper_four_164 certificate⟩ :
      {N : ℕ | IntegerSchurProperty 4 N}.Nonempty)
  exact le_of_not_gt (fun h => integer_lower_four h succeeds)

/-- The exact discrete value follows when the prior upper bound at 45 is supplied. -/
theorem integer_schur_number_four_of_upper (prior : IntegerSchurProperty 4 45) :
    integerSchurNumber 4 = 45 := by
  refine le_antisymm (Nat.sInf_le prior) ?_
  have succeeds : IntegerSchurProperty 4 (integerSchurNumber 4) :=
    Nat.sInf_mem (⟨45,prior⟩ : {N : ℕ | IntegerSchurProperty 4 N}.Nonempty)
  exact le_of_not_gt (fun h => integer_lower_four h succeeds)

/-- Four colours give a strict interval/discrete gap from the exact finite
quarter-grid exclusion and the two explicit colourings. -/
theorem interval_schur_gap_four
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    intervalSchurNumber 4 < (integerSchurNumber 4 : ℝ) := by
  rw [interval_schur_number_four certificate]
  have lower : (45:ℝ) ≤ integerSchurNumber 4 := by
    exact_mod_cast integer_schur_number_four_lower certificate
  linarith

/-- The universal equality in the source conjecture fails at four colours. -/
theorem interval_schur_conjecture_fails
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    ¬ ∀ r, 0 < r → intervalSchurNumber r = (integerSchurNumber r : ℝ) :=
  fun h => (interval_schur_gap_four certificate).ne (h 4 (by decide))

#print axioms lower_word_avoids
#print axioms integer_word_avoids
#print axioms interval_lower_four
#print axioms interval_schur_number_four
#print axioms interval_schur_conjecture_fails

end KiwiLean.Wave51_7
