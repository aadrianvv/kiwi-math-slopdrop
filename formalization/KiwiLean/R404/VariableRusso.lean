import KiwiLean.R404.VariableHarris
import KiwiLean.R404.FiniteBernoulliRusso

/-! Margulis–Russo for a finite set of sites whose common parameter varies,
with arbitrary fixed probabilities on every site outside that set. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory ProbabilityTheory Pivotal
open scoped Classical

variable {S : Set Site} {A : Set Config}

theorem pivotal_sections (a : IncreasingColors A) (x : Site) :
    pivotal A x = sectionAt x true A \ sectionAt x false A := by
  ext ω
  have up : Function.update ω x false ∈ A → Function.update ω x true ∈ A :=
    fun h => a h (section_below x (by simp) (fun _ e => e))
  have hu : Function.update ω x (ω x) = ω := Function.update_eq_self x ω
  simp only [pivotal,flipAt,mem_ofPred_eq,mem_sdiff,sectionAt]
  cases e : ω x <;> rw [e] at hu <;> simp only [hu,Bool.not_false,Bool.not_true] at up ⊢ <;> grind

theorem pivotal_reads (loc : ReadsSites S A) (a : IncreasingColors A) (x : Site) :
    ReadsSites (S \ {x}) (pivotal A x) := by
  rw [pivotal_sections a]
  intro ω ν h
  exact and_congr (reads_sectionAt loc x true ω ν h)
    (not_congr (reads_sectionAt loc x false ω ν h))

theorem section_pivotal (a : IncreasingColors A) {x y : Site} (ne : y ≠ x) (b : Bool) :
    sectionAt x b (pivotal A y) = pivotal (sectionAt x b A) y := by
  rw [pivotal_sections a,pivotal_sections (section_up a _ _)]
  ext ω
  simp only [sectionAt,mem_sdiff,mem_ofPred_eq]
  rw [Function.update_comm ne, Function.update_comm ne]

def varyOn (T : Finset Site) (f : Site → Bias) (p : Bias) (x : Site) :=
  if x ∈ T then p else f x

theorem varying_section {x : Site} {T : Finset Site}
    (f : Site → Bias) (p : Bias) (fin : S.Finite) (loc : ReadsSites S A) (b : Bool) :
    (variableLaw (varyOn (insert x T) f p)).real (sectionAt x b A) =
      (variableLaw (varyOn T f p)).real (sectionAt x b A) := by
  apply variable_eq fin.sdiff (reads_sectionAt loc x b)
  intro y hy
  simp [varyOn,show y ≠ x from hy.2]

theorem varying_split {x : Site} {T : Finset Site}
    (f : Site → Bias) (p : Bias) (fin : S.Finite) (loc : ReadsSites S A) :
    (variableLaw (varyOn (insert x T) f p)).real A =
      (p:ℝ) * (variableLaw (varyOn T f p)).real (sectionAt x true A) +
      (1-(p:ℝ)) * (variableLaw (varyOn T f p)).real (sectionAt x false A) := by
  rw [split_site _ fin loc x,varying_section f p fin loc,varying_section f p fin loc,
    show varyOn (insert x T) f p x = p by simp [varyOn]]

theorem varying_pivot {x : Site} {T : Finset Site}
    (f : Site → Bias) (p : Bias) (fin : S.Finite) (loc : ReadsSites S A)
    (a : IncreasingColors A) :
    (variableLaw (varyOn (insert x T) f p)).real (pivotal A x) =
      (variableLaw (varyOn T f p)).real (sectionAt x true A) -
      (variableLaw (varyOn T f p)).real (sectionAt x false A) := by
  have inc : sectionAt x false A ⊆ sectionAt x true A :=
    fun _ h => a h (section_below x (by simp) (fun _ e => e))
  rw [pivotal_sections a,measureReal_sdiff inc
    (cylinder_measurable fin.sdiff (reads_sectionAt loc x false)),
    varying_section f p fin loc,varying_section f p fin loc]


theorem variable_russo (T : Finset Site) (f : Site → Bias) (fin : S.Finite)
    (loc : ReadsSites S A) (a : IncreasingColors A) :
    ∃ F : ℝ → ℝ, ∀ p : Bias, F p = (variableLaw (varyOn T f p)).real A ∧
      HasDerivAt F (∑ i ∈ T, (variableLaw (varyOn T f p)).real (pivotal A i)) (p:ℝ) := by
  induction T using Finset.induction_on generalizing S A with
  | empty =>
    refine ⟨fun _ => (variableLaw f).real A,fun p => ⟨?_,?_⟩⟩
    · rw [show varyOn ∅ f p = f by funext y; simp [varyOn]]
    simpa using hasDerivAt_const (p:ℝ) ((variableLaw f).real A)
  | @insert x T hx ih =>
    obtain ⟨U,hu⟩ := ih fin.sdiff (reads_sectionAt loc x true) (section_up a _ _)
    obtain ⟨V,hv⟩ := ih fin.sdiff (reads_sectionAt loc x false) (section_up a _ _)
    refine ⟨fun r => r*U r+(1-r)*V r,fun p => ⟨?_,?_⟩⟩
    · dsimp only
      rw [(hu p).1,(hv p).1,varying_split f p fin loc]
    have eq (y : Site) (hy : y ∈ T) :
        (variableLaw (varyOn (insert x T) f p)).real (pivotal A y) =
        (p:ℝ) * (variableLaw (varyOn T f p)).real (pivotal (sectionAt x true A) y) +
        (1-(p:ℝ)) * (variableLaw (varyOn T f p)).real (pivotal (sectionAt x false A) y) := by
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      rw [varying_split f p fin.sdiff (pivotal_reads loc a y),section_pivotal a ne,
        section_pivotal a ne]
    rw [Finset.sum_insert hx,varying_pivot f p fin loc a,Finset.sum_congr rfl eq,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have dr := hasDerivAt_id' (p:ℝ)
    have d := (dr.mul (hu p).2).add (((hasDerivAt_const (p:ℝ) (1:ℝ)).sub dr).mul (hv p).2)
    convert d using 1
    rw [(hu p).1,(hv p).1]
    simp only [Pi.sub_apply]
    ring

theorem variable_diff_russo (T : Finset Site) (f : Site → Bias) (fin : S.Finite)
    (loc : ReadsSites S A) (a : IncreasingColors A) (u v : Bias) (uv : (u:ℝ) < v) :
    ∃ p : Bias, (p:ℝ) ∈ Ioo (u:ℝ) (v:ℝ) ∧
      (variableLaw (varyOn T f v)).real A - (variableLaw (varyOn T f u)).real A =
        ((v:ℝ)-u) * ∑ i ∈ T, (variableLaw (varyOn T f p)).real (pivotal A i) := by
  obtain ⟨F,hF⟩ := variable_russo T f fin loc a
  have diff : DifferentiableOn ℝ F (Icc (u:ℝ) (v:ℝ)) := by
    intro x hx
    let p : Bias := ⟨x,u.property.1.trans hx.1,hx.2.trans v.property.2⟩
    exact (hF p).2.differentiableAt.differentiableWithinAt
  obtain ⟨r, hr, h⟩ := exists_deriv_eq_slope F uv diff.continuousOn (diff.mono Ioo_subset_Icc_self)
  let p : Bias := ⟨r,u.property.1.trans hr.1.le,hr.2.le.trans v.property.2⟩
  refine ⟨p,hr,?_⟩
  rw [← (hF v).1,← (hF u).1,← (hF p).2.deriv]
  rw [eq_div_iff (sub_ne_zero.mpr uv.ne')] at h
  rw [mul_comm]; exact h.symm

#print axioms variable_diff_russo
end KiwiLean.R404.Triangular.GPSMarks
