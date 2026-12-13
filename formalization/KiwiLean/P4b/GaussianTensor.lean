import KiwiLean.P4b.GaussianLine
import Mathlib.MeasureTheory.Constructions.Pi

/-! Marginalization and independence preserve both analytic estimates. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem PL.prod [NormedSpace ℝ E] [NormedSpace ℝ F] (hp : PL μ) (hq : PL ν) :
    PL (μ.prod ν) := by
  intro u v hu hv hs f g h hf hg hh hfg
  rw [integral_prod f hf.int,integral_prod g hg.int,integral_prod h hh.int]
  refine hp hu hv hs hf.avg hg.avg hh.avg ?_
  intro x y
  exact hq hu hv hs (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) (hh.comp (continuous_const.prodMk continuous_id))
    (fun z w ↦ hfg (x,z) (y,w))

theorem Shift.prod {x : E} {y : F} {a b : ℝ} (hp : Shift μ x a) (hq : Shift ν y b) :
    Shift (μ.prod ν) (x,y) (a+b) := by
  intro f hf
  have ht : Test (fun z ↦ f (z+(x,y))^2) := hf.sq.comp (continuous_id.add continuous_const)
  have hu : Test (fun z ↦ (∫ v, f (z+x,v) ∂ν)^2) :=
    (hf.avg (ν := ν)).sq.comp (continuous_id.add continuous_const)
  rw [integral_prod f hf.int,integral_prod _ ht.int,exp_add,mul_assoc]
  refine (hp (hf.avg (ν := ν))).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos a).le)
  rw [← integral_const_mul]
  refine integral_mono hu.int (((ht.avg (ν := ν)).int).const_mul _) ?_
  intro z
  exact hq (hf.comp (g := fun w ↦ (z+x,w)) (continuous_const.prodMk continuous_id))

end

abbrev source (n : ℕ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

private lemma zero_int (f : (Fin 0 → ℝ) → ℝ) :
    (∫ x, f x ∂source 0) = f 0 := by
  calc
    _ = ∫ _x, f 0 ∂source 0 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ congrArg f (Subsingleton.elim x 0))
    _ = _ := by simp

variable {n : ℕ}

private def prep (p : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ := Fin.cons p.1 p.2

private lemma cont_prep : Continuous (@prep n) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa [prep] using (continuous_fst (X := ℝ) (Y := Fin n → ℝ))
  | succ i => simpa [prep,Function.comp_def] using ((continuous_apply i).comp
      (continuous_snd (X := ℝ) (Y := Fin n → ℝ)))

private lemma prep_add (x y : ℝ × (Fin n → ℝ)) : prep (x + y) = prep x + prep y := by
  ext i
  cases i using Fin.cases <;> simp [prep]

private lemma prep_smul (t : ℝ) (x : ℝ × (Fin n → ℝ)) : prep (t • x) = t • prep x := by
  ext i
  cases i using Fin.cases <;> simp [prep]

private lemma prep_int (f : (Fin (n+1) → ℝ) → ℝ) :
    (∫ x, f x ∂source (n+1)) = ∫ p, f (prep p) ∂(gaussianReal 0 1).prod (source n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have h : MeasurePreserving e (source (n+1)) ((gaussianReal 0 1).prod (source n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ gaussianReal 0 1) 0
  have he : ⇑e.symm = @prep n := by
    funext p
    exact Fin.insertNth_zero' p.1 p.2
  rw [← he]
  exact ((h.symm e).integral_comp' f).symm

theorem source_pl (n : ℕ) : PL (source n) := by
  induction n with
  | zero =>
    intro u v _ _ _ f g h _ _ _ hfg
    rw [zero_int,zero_int,zero_int]
    simpa using hfg 0 0
  | succ n ih =>
    intro u v hu hv hs f g h hf hg hh hfg
    rw [prep_int,prep_int,prep_int]
    refine (standard_pl.prod ih) hu hv hs (hf.comp cont_prep) (hg.comp cont_prep)
      (hh.comp cont_prep) ?_
    intro x y
    simpa only [Function.comp_apply,prep_add,prep_smul] using hfg (prep x) (prep y)

theorem source_shift (w : Fin n → ℝ) : Shift (source n) w (∑ i, (w i)^2) := by
  induction n with
  | zero =>
    intro f _
    rw [zero_int,zero_int]
    simp [Subsingleton.elim w 0]
  | succ n ih =>
    intro f hf
    let y := fun i : Fin n ↦ w i.succ
    have he : prep (w 0,y) = w := by
      ext i
      cases i using Fin.cases <;> simp [prep,y]
    have h := Shift.prod (standard_shift (w 0)) (ih y) (hf.comp cont_prep)
    rw [prep_int,prep_int,Fin.sum_univ_succ]
    simpa only [Function.comp_apply,prep_add,he] using h

#print axioms source_pl
#print axioms source_shift
end
end KiwiLean.P4b.Gauss
