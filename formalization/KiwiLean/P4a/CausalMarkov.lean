import KiwiLean.P4a.CausalShift

/-! A deterministic-time Markov property for countable families of
future times, allowing arbitrary measurable events in the whole past. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {Ω ι T S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace S] {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

def StationaryState (Z : ℝ → Ω → S) (P : Measure Ω) : Prop :=
  ∀ s : ℝ, IdentDistrib (fun ω t ↦ Z t ω) (fun ω t ↦ Z (s+t) ω) P P

def history (Z : ℝ → Ω → S) (s : ℝ) (ω : Ω) (r : Iic s) := Z r ω

def MarkovState [Add S] (Z : ℝ → Ω → S) (P : Measure Ω) : Prop :=
  ∀ {T : Type} [Countable T] (q : T → ℝ), (∀ i, 0 ≤ q i) → ∀ s : ℝ,
  ∃ (g : S → T → S) (N : Ω → T → S), Measurable g ∧ Measurable N ∧
    IndepFun N (history Z s) P ∧
      (fun ω i ↦ Z (s+q i) ω) =ᵐ[P] fun ω ↦ g (Z s ω) + N ω

def innovation (u : ι → Causal) (s : ℝ) (q : T → ℝ) (x : T × ι) :=
  (u x.2).load (s+q x.1) - cut s ((u x.2).load (s+q x.1))

def old (u : ι → Causal) (s : ℝ) (x : Iic s × ι) :=
  (u x.2).load x.1

theorem innovation_orthogonal (u : ι → Causal) (s : ℝ) (q : T → ℝ)
    (x : T × ι) (y : Iic s × ι) : ⟪innovation u s q x,old u s y⟫ = 0 :=
  cut_past s _ _ y.1.property

theorem Predicts.forecast [Countable ι] [Countable T] {u : ι → Causal} {output : Causal}
    (h : Predicts J u output) (q : T → ℝ) (hq : ∀ i, 0 ≤ q i) (s : ℝ) :
    ∃ g : (ι → ℝ) → T → ι → ℝ, Measurable g ∧
      (fun ω i ↦ state J u (s+q i) ω) =ᵐ[P]
        fun ω ↦ g (state J u s ω) + (fun i j ↦ J (innovation u s q (i,j)) ω) := by
  have he (i : T) (j : ι) : ∃ f : (ι → ℝ) → ℝ, Measurable f ∧
      ⇑(J (cut s ((u j).load (s+q i)))) =ᵐ[P] f ∘ state J u s := h s _ (hq i) (some j)
  choose g hg hh using he
  refine ⟨fun z i j ↦ g i j z,
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hg i j,?_⟩
  have ha (i : T) (j : ι) :
      ∀ᵐ ω ∂P, state J u (s+q i) ω j =
        g i j (state J u s ω) + J (innovation u s q (i,j)) ω := by
    unfold innovation
    rw [map_sub]
    filter_upwards [hh i j,Lp.coeFn_sub (J ((u j).load (s+q i)))
      (J (cut s ((u j).load (s+q i))))] with ω hx hy
    rw [hy,Pi.sub_apply,hx,Function.comp_apply,add_sub_cancel]
    rfl
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (ha i))] with ω hω
  exact funext fun i ↦ funext (hω i)

theorem state_stationary (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Causal) : StationaryState (state J u) P := by
  intro s
  exact (causal_shift hJ (fun x : ℝ × ι ↦ u x.2) Prod.fst s).comp
    (u := fun f t i ↦ f (t,i))
    (Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (t,i))

theorem Predicts.markov [Countable ι] {u : ι → Causal} {output : Causal}
    (h : Predicts J u output)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) : MarkovState (state J u) P := by
  intro T _ q hq s
  obtain ⟨g,hg,he⟩ := h.forecast q hq s
  refine ⟨g,fun ω i j ↦ J (innovation u s q (i,j)) ω,hg,
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Isonormal.eval_meas J _,?_,he⟩
  have hm {A : Type} : Measurable (fun (f : A × ι → ℝ) i j ↦ f (i,j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i,j)
  exact (Isonormal.eval_indep hJ (innovation u s q) (old u s)
    (innovation_orthogonal u s q)).comp (hm (A := T)) (hm (A := Iic s))

#print axioms state_stationary
#print axioms Predicts.markov
end
end KiwiLean.P4a
