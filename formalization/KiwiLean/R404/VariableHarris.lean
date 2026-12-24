import KiwiLean.R404.VariableLaw

/-! One-site conditioning and opposite-monotonicity Harris inequality for
independent triangular-lattice colours with a different bias at each site. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular.GPSMarks
open Pivotal

def sectionAt (x : Site) (b : Bool) (A : Set Config) : Set Config :=
  {ω | Function.update ω x b ∈ A}

theorem reads_sectionAt {S : Set Site} {A : Set Config} (loc : ReadsSites S A)
    (x : Site) (b : Bool) : ReadsSites (S \ {x}) (sectionAt x b A) := by
  intro ω ν h
  apply loc
  intro y hy
  by_cases e : y = x
  · simp [e]
  · simp [e,h y ⟨hy,e⟩]

theorem split_site (f : Site → Bias) {S : Set Site} {A : Set Config}
    (fin : S.Finite) (loc : ReadsSites S A) (x : Site) :
    (variableLaw f).real A =
      (f x : ℝ) * (variableLaw f).real (sectionAt x true A) +
      (1 - (f x : ℝ)) * (variableLaw f).real (sectionAt x false A) := by
  let D : Set Config := {ω | ω x = true}
  have d : ReadsSites {x} D := fun ω ν h => by simp [D,h x rfl]
  have dc : ReadsSites {x} Dᶜ := fun ω ν h => not_congr (d ω ν h)
  have m := cylinder_measurable (finite_singleton _) d
  have off : Disjoint {x} (S \ {x}) := Set.disjoint_left.mpr fun _ h h' => h'.2 h
  have partition : A = (D ∩ sectionAt x true A) ∪ (Dᶜ ∩ sectionAt x false A) := by
    ext ω
    have hu : Function.update ω x (ω x) = ω := Function.update_eq_self x ω
    cases e : ω x <;> rw [e] at hu <;> simp [D,sectionAt,e,hu]
  calc
    _ = (variableLaw f).real (D ∩ sectionAt x true A) +
        (variableLaw f).real (Dᶜ ∩ sectionAt x false A) := by
      conv => lhs; rw [partition]
      exact measureReal_union (Set.disjoint_left.mpr fun _ h h' => h'.1 h.1)
        (m.compl.inter (cylinder_measurable fin.sdiff (reads_sectionAt loc _ _)))
    _ = _ := by
      rw [variable_inter f (finite_singleton x) fin.sdiff off d (reads_sectionAt loc x true),
        variable_inter f (finite_singleton x) fin.sdiff off dc (reads_sectionAt loc x false),
        probReal_compl_eq_one_sub m, show (variableLaw f).real D = (f x : ℝ) from variable_true f x]

theorem section_below (x : Site) {b c : Bool} (bc : c = true → b = true)
    {ω ν : Config} (h : colorBelow ω ν) :
    colorBelow (Function.update ω x b) (Function.update ν x c) := by
  intro y
  by_cases e : y = x
  · simpa [e] using bc
  · simpa [e] using h y

theorem section_up {A : Set Config} (a : IncreasingColors A) (x : Site) (b : Bool) :
    IncreasingColors (sectionAt x b A) :=
  fun _ _ h hu => a h (section_below x (fun e => e) hu)

theorem section_down {A : Set Config} (a : DownwardColors A) (x : Site) (b : Bool) :
    DownwardColors (sectionAt x b A) :=
  fun _ _ h hu => a h (section_below x (fun e => e) hu)


theorem variable_harris (f : Site → Bias) {S : Set Site} {A B : Set Config}
    (fin : S.Finite) (loc : ReadsSites S A) (lob : ReadsSites S B)
    (a : IncreasingColors A) (b : DownwardColors B) :
    (variableLaw f).real (A ∩ B) ≤ (variableLaw f).real A * (variableLaw f).real B := by
  induction S, fin using Set.Finite.induction_on generalizing A B with
  | empty => exact (variable_inter f finite_empty finite_empty (by simp) loc lob).le
  | @insert x S hx fin ih =>
    have la (c) : ReadsSites S (sectionAt x c A) := by
      simpa [hx] using reads_sectionAt loc x c
    have lb (c) : ReadsSites S (sectionAt x c B) := by
      simpa [hx] using reads_sectionAt lob x c
    have step (c) := ih (la c) (lb c) (section_up a x c) (section_down b x c)
    have inc : (variableLaw f).real (sectionAt x false A) ≤
        (variableLaw f).real (sectionAt x true A) :=
      measureReal_mono (fun _ h => a h (section_below x (by simp) (fun _ e => e)))
    have dec : (variableLaw f).real (sectionAt x true B) ≤
        (variableLaw f).real (sectionAt x false B) :=
      measureReal_mono (fun _ h => b h (section_below x (by simp) (fun _ e => e)))
    have both : ReadsSites (insert x S) (A ∩ B) := by simpa using loc.inter lob
    rw [split_site f (fin.insert x) both x, split_site f (fin.insert x) loc x,
      split_site f (fin.insert x) lob x]
    have p := (f x).property.1
    have q := sub_nonneg.mpr (f x).property.2
    refine (add_le_add (mul_le_mul_of_nonneg_left (step true) p)
      (mul_le_mul_of_nonneg_left (step false) q)).trans ?_
    have h := mul_nonneg (mul_nonneg p q)
      (mul_nonneg (sub_nonneg.mpr inc) (sub_nonneg.mpr dec))
    linarith only [h]

#print axioms split_site
#print axioms variable_harris
end KiwiLean.R404.Triangular.GPSMarks
