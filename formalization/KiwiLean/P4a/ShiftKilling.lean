import KiwiLean.P4a.IsonormalShift
import KiwiLean.P4a.DipCover

/-! The two endpoint states are held fixed in the rank-one change of law.
The killed measure therefore has a positive L² density on the entire
negative endpoint region, not only on its own support. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {E Ω ι κ S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}
    [MeasurableSpace S] [Countable ι] {X Y : Ω → ι → ℝ} {Z : Ω → S}

theorem Isonormal.keep_ac [Countable κ]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : κ → E) (v : ι → E) {R : (κ → ℝ) → S} (hR : Measurable R)
    {b : E} (hu : ∀ i, ⟪u i,b⟫ = 0) {g : ι → ℝ} (hv : ∀ i, ⟪v i,b⟫ = g i)
    (m : ℝ) :
    P.map (fun ω ↦ (R (fun j ↦ J (u j) ω),fun i ↦ J (v i) ω + m * g i)) ≪
    P.map (fun ω ↦ (R (fun j ↦ J (u j) ω),fun i ↦ J (v i) ω)) := by
  let U := Sum.elim u v
  let F := fun (y : κ ⊕ ι → ℝ) ↦ (R (y ∘ Sum.inl),y ∘ Sum.inr)
  have hm : Measurable F := (hR.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j : κ ⊕ ι))).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i : κ ⊕ ι))
  have hs := (shift_ac hJ U b m).map hm
  have he (ω : Ω) : F (fun i ↦ J (U i) ω + m * ⟪U i,b⟫) =
      (R (fun j ↦ J (u j) ω),fun i ↦ J (v i) ω + m * g i) := by
    simp only [F,Function.comp_def,U,Sum.elim_inl,Sum.elim_inr,hu,hv,mul_zero,add_zero]
  rw [Measure.map_map hm (Measurable.of_eval fun i ↦ (eval_meas J (U i)).add_const _),
    Measure.map_map hm (Measurable.of_eval fun i ↦ eval_meas J (U i))] at hs
  simp only [Function.comp_def,he] at hs
  exact hs

theorem survive_ac (hZ : Measurable Z) (hX : Measurable X) (hY : Measurable Y)
    (h : P.map (fun ω ↦ (Z ω,Y ω)) ≪ P.map (fun ω ↦ (Z ω,X ω))) :
    (P.restrict (survive Y)).map Z ≪ (P.restrict (survive X)).map Z := by
  let V := survive (Prod.snd : S × (ι → ℝ) → ι → ℝ)
  have hv : MeasurableSet V := measurable_survive measurable_snd
  have h' := (h.restrict V).map measurable_fst
  rw [Measure.restrict_map (hZ.prodMk hY) hv,Measure.restrict_map (hZ.prodMk hX) hv,
    Measure.map_map measurable_fst (hZ.prodMk hY),Measure.map_map measurable_fst (hZ.prodMk hX)] at h'
  exact h'

def negative (r : S → ℝ) := {z | r z < 0}

theorem killed_shift [IsFiniteMeasure P] {μ : Measure S} [IsFiniteMeasure μ]
    {z : Ω → S × S} {g : ℝ → ℝ} {q : ι → ℝ} {t : ℝ} {i j : ι}
    (hX : Measurable X) (hz : Measurable z)
    (hf : EquivalentL2 (μ.prod μ) (P.map z))
    (hreg : WindowRegular P q X) (hg : Dip t g)
    (hq : ∀ k, q k ∈ Icc 0 t) (hi : q i = 0) (hj : q j = t)
    {r : S → ℝ} (hr : Measurable r)
    (hri : ∀ᵐ ω ∂P, X ω i = r (z ω).1) (hrj : ∀ᵐ ω ∂P, X ω j = r (z ω).2)
    (hbi : ∀ᵐ ω ∂P, X ω i ≠ 0) (hbj : ∀ᵐ ω ∂P, X ω j ≠ 0)
    (hs : ∀ m : ℝ, P.map (fun ω ↦ (z ω,fun k ↦ X ω k + m * g (q k))) ≪
      P.map (fun ω ↦ (z ω,X ω))) :
    EquivalentL2 ((μ.restrict (negative r)).prod (μ.restrict (negative r)))
      ((P.restrict (survive X)).map z) := by
  have hD : MeasurableSet (negative r) := measurableSet_lt hr measurable_const
  rw [Measure.prod_restrict]
  refine hf.killed (V := fun n ↦ survive (fun ω k ↦ X ω k + (n:ℝ) * g (q k)))
    hz (hD.prod hD) ?_ ?_ ?_
  · filter_upwards [hri,hrj,hbi,hbj] with ω hi' hj' h₀ h₁ hω
    exact ⟨hi'.symm.trans_lt (lt_of_le_of_ne (hω i) h₀),hj'.symm.trans_lt (lt_of_le_of_ne (hω j) h₁)⟩
  · filter_upwards [hri,hrj,hg.cover hreg hq hi hj] with ω hi' hj' hc hω
    exact hc (hi'.trans_lt hω.1) (hj'.trans_lt hω.2)
  · intro n
    exact survive_ac hz hX (Measurable.of_eval fun k ↦
      ((measurable_pi_apply k).comp hX).add_const _) (hs n)

#print axioms Isonormal.keep_ac
#print axioms killed_shift
end
end KiwiLean.P4a
