import KiwiLean.S0005.StoppedPath

/-! # Uniqueness of the Brownian path law

At a finite set of positive times, adjoining a new maximum amounts to adding
one independent Gaussian increment. The finite-coordinate projections
then determine the measure on the product σ-algebra.
-/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W V : ℝ → Ω → ℂ}

private def crop (W : ℝ → Ω → ℂ) (S : Finset ℝ) (ω : Ω) (r : ℝ) :=
  if r ∈ S then W r ω else 0

private def extend (s t : ℝ) (p : (ℝ → ℂ) × ℂ) (r : ℝ) :=
  if r = t then p.1 s + p.2 else p.1 r

private theorem extend_meas (s t : ℝ) : Measurable (extend s t) := by
  apply Measurable.of_eval
  intro r
  by_cases hr : r = t <;> simp only [extend,hr,ite_true,ite_false] <;> fun_prop

private theorem crop_meas (h : Brownian μ W) (S : Finset ℝ) : Measurable (crop W S) := by
  apply Measurable.of_eval
  intro r
  by_cases hr : r ∈ S
  · simpa only [crop,hr,ite_true] using h.at_meas r
  · simp only [crop,hr,ite_false]
    exact measurable_const

variable [IsProbabilityMeasure μ]

private theorem crop_insert (h : Brownian μ W) {S : Finset ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) (hm : s ∈ insert (0:ℝ) S)
    (hb : ∀ r ∈ S, r ∈ Icc (0:ℝ) s) :
    μ.map (crop W (insert t S)) =
      ((μ.map (crop W S)).prod (planeNormal (t-s))).map (extend s t) := by
  let f (p : ℝ → ℂ) (r : ℝ) := if r ∈ S then p r else 0
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro r
    by_cases hr : r ∈ S <;> simp only [f,hr,ite_true,ite_false] <;> fun_prop
  have he : f ∘ history W s = crop W S := by
    funext ω r
    by_cases hr : r ∈ S
    · simp [f,crop,hr,history_eval (hb r hr)]
    · simp [f,crop,hr]
  have hi : IndepFun (crop W S) (W t - W s) μ := by
    rw [← he]
    exact (h.indep hs hst ht).comp hf measurable_id
  have hd : Measurable (W t - W s) := (h.at_meas t).sub (h.at_meas s)
  have heq := hi.map_prod_eq_prod_map_map (crop_meas h S).aemeasurable hd.aemeasurable
  rw [(h.increment hs hst ht).map_eq] at heq
  rw [← heq,Measure.map_map (extend_meas s t) ((crop_meas h S).prodMk hd)]
  apply Measure.map_congr
  filter_upwards [h.start] with ω hω
  have hw : crop W S ω s = W s ω := by
    by_cases hmem : s ∈ S
    · simp [crop,hmem]
    have hz : s = 0 := (Finset.mem_insert.mp hm).resolve_right hmem
    simp [crop,hz,hω]
  funext r
  by_cases hr : r = t
  · subst r
    simp only [Function.comp_apply,extend,ite_true,hw,Pi.sub_apply,add_sub_cancel]
    simp [crop]
  · simp [extend,crop,hr]

private theorem crop_unique {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {Z : ℝ → Λ → ℂ} (h : Brownian μ W) (k : Brownian ν Z) (S : Finset ℝ)
    (hs : ∀ r ∈ S, r ∈ Ioc (0:ℝ) 1) : μ.map (crop W S) = ν.map (crop Z S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have a : crop W ∅ = fun _ _ => 0 := by funext ω s; simp [crop]
    have b : crop Z ∅ = fun _ _ => 0 := by funext ω s; simp [crop]
    rw [a,b,Measure.map_const,Measure.map_const,measure_univ,measure_univ]
  | insert t S ht ih =>
    have ht' := hs t (Finset.mem_insert_self ..)
    have hS (r : ℝ) (hr : r ∈ S) := hs r (Finset.mem_insert_of_mem hr)
    let T := insert (0:ℝ) S
    have hT : T.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
    let s := T.max' hT
    have hm : s ∈ T := Finset.max'_mem T hT
    have h0 : 0 ≤ s := Finset.le_max' T _ (Finset.mem_insert_self ..)
    have hst : s < t := by
      rcases Finset.mem_insert.mp hm with he | he
      · exact he ▸ ht'.1
      · exact ht s he
    have hb (r : ℝ) (hr : r ∈ S) : r ∈ Icc (0:ℝ) s :=
      ⟨(hS r hr).1.le, Finset.le_max' T _ (Finset.mem_insert_of_mem hr)⟩
    rw [crop_insert h h0 hst ht'.2 hm hb,crop_insert k h0 hst ht'.2 hm hb,ih hS]

omit [IsProbabilityMeasure μ] in
private theorem history_projection (h : Brownian μ W) (J : Finset ℝ) :
    (μ.map (history W 1)).map J.restrict =
      (μ.map (crop W ((J.image (fun r => max (0:ℝ) (min 1 r))).erase 0))).map
        (fun p (r : J) => p (max (0:ℝ) (min 1 (r:ℝ)))) := by
  let S := (J.image (fun r => max (0:ℝ) (min 1 r))).erase 0
  have hp : Measurable (fun (p : ℝ → ℂ) (r : J) => p (max (0:ℝ) (min 1 (r:ℝ)))) := by
    fun_prop
  rw [Measure.map_map (by fun_prop) (h.history_meas 1),
    Measure.map_map hp (crop_meas h S)]
  apply Measure.map_congr
  filter_upwards [h.start] with ω hω
  funext r
  change W (max (0:ℝ) (min 1 (r:ℝ))) ω = crop W S ω _
  by_cases hr : max (0:ℝ) (min 1 (r:ℝ)) = 0
  · simp [crop,hr,hω]
  · have hm : max (0:ℝ) (min 1 (r:ℝ)) ∈ S :=
      Finset.mem_erase.mpr ⟨hr,Finset.mem_image_of_mem _ r.property⟩
    simp [crop,hm]

theorem Brownian.path_law_unique {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {Z : ℝ → Λ → ℂ} (h : Brownian μ W) (k : Brownian ν Z) :
    μ.map (history W 1) = ν.map (history Z 1) := by
  let P (J : Finset ℝ) := (ν.map (history Z 1)).map J.restrict
  refine IsProjectiveLimit.unique (α:= fun _ : ℝ => ℂ) (P:=P) ?_ (fun _ => rfl)
  intro J
  unfold P
  rw [history_projection h,history_projection k]
  have hb (r : ℝ) (hr : r ∈ (J.image (fun r => max (0:ℝ) (min 1 r))).erase 0) :
      r ∈ Ioc (0:ℝ) 1 := by
    obtain ⟨hr,hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr'
    exact ⟨lt_of_le_of_ne (le_max_left ..) (Ne.symm hr),max_le zero_le_one (min_le_left ..)⟩
  rw [crop_unique h k _ hb]

theorem Brownian.path_law (h : Brownian μ W) (k : Brownian μ V) :
    μ.map (history W 1) = μ.map (history V 1) :=
  h.path_law_unique k

#print axioms Brownian.path_law_unique
#print axioms Brownian.path_law
end KiwiLean.S0005
