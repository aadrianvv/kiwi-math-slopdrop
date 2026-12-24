import KiwiLean.P5e.RestartRace

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000


variable {τ σ : Path → ℝ≥0∞} {A D : Set Path}

theorem Stop.of_agree (hm : Measurable τ)
    (he : ∀ x y, τ x ≠ ∞ → Agree (τ x).toNNReal x y → τ y = τ x) : Stop τ := by
  refine ⟨hm,fun s => ⟨measurableSet_le hm measurable_const,?_⟩⟩
  have hh (x y : Path) (ha : Agree s x y) (hx : τ x ≤ (s:ℝ≥0∞)) : τ y ≤ (s:ℝ≥0∞) := by
    have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
    have hl := ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hf).le.trans hx)
    exact (he x y hf (fun t ht => ha t (ht.trans hl))).le.trans hx
  exact fun x y ha => ⟨hh x y ha,hh y x (fun t ht => (ha t ht).symm)⟩

def after (τ σ : Path → ℝ≥0∞) (x : Path) := τ x + σ (fresh τ x)

theorem after_finite {x : Path} :
    after τ σ x ≠ ∞ ↔ τ x ≠ ∞ ∧ σ (fresh τ x) ≠ ∞ := ENNReal.add_ne_top

theorem agree_after (ht : Stop τ) {x y : Path} (hf : after τ σ x ≠ ∞)
    (he : Agree (after τ σ x).toNNReal x y) :
    Agree (τ x).toNNReal x y ∧
    Agree (σ (fresh τ x)).toNNReal (fresh τ x) (fresh τ y) := by
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  rw [after,ENNReal.toNNReal_add h₁ h₂] at he
  have ha : Agree (τ x).toNNReal x y :=
    fun t hh => he t (hh.trans le_self_add)
  refine ⟨ha,fun t hh => ?_⟩
  have hu : (τ x).toNNReal + t ≤ (τ x).toNNReal + (σ (fresh τ x)).toNNReal :=
    add_le_add le_rfl hh
  rw [fresh,fresh,ht.equal_of_agree h₁ ha,shift_apply,shift_apply,he _ hu,ha _ le_rfl]

theorem Stop.after (ht : Stop τ) (hs : Stop σ) : Stop (Restart.after τ σ) := by
  refine Stop.of_agree (τ := Restart.after τ σ) (ht.meas.add (hs.meas.comp (fresh_meas ht))) ?_
  intro x y hf he
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  obtain ⟨ha,hb⟩ := agree_after ht hf he
  rw [Restart.after,Restart.after,ht.equal_of_agree h₁ ha,hs.equal_of_agree h₂ hb]

theorem Decided.after (ha : Decided τ A) (ht : Stop τ) (hd : Decided σ D) :
    Decided (Restart.after τ σ) (A ∩ fresh τ ⁻¹' D) := by
  refine ⟨ha.1.inter (hd.1.preimage (fresh_meas ht)),fun x hx => ?_⟩
  obtain ⟨h₁,hA⟩ := ha.2 x hx.1
  obtain ⟨h₂,hD⟩ := hd.2 (fresh τ x) hx.2
  have hf : Restart.after τ σ x ≠ ∞ := after_finite.mpr ⟨h₁,h₂⟩
  refine ⟨hf,fun y he => ?_⟩
  obtain ⟨hu,hv⟩ := agree_after ht hf he
  exact ⟨hA y hu,hD _ hv⟩

theorem fresh_after {x : Path} (hf : after τ σ x ≠ ∞) :
    fresh (after τ σ) x = fresh σ (fresh τ x) := by
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  change shift x (after τ σ x).toNNReal =
    shift (shift x (τ x).toNNReal) (σ (fresh τ x)).toNNReal
  rw [after,ENNReal.toNNReal_add h₁ h₂,shift_add]

def delay (τ : Path → ℝ≥0∞) (R : ℝ≥0) (x : Path) := τ x + (R:ℝ≥0∞)

theorem Stop.delay (ht : Stop τ) (R : ℝ≥0) : Stop (Restart.delay τ R) :=
  ht.after (const_stop R)

theorem normWindow_known {T : Set Piece} (hT : MeasurableSet T) (R : ℝ≥0) :
    Known R (normWindow R ⁻¹' T) := by
  refine ⟨hT.preimage (normWindow_meas _),fun x y he => ?_⟩
  have hh : normWindow R x = normWindow R y := by
    apply ContinuousMap.ext
    intro u
    have hl : time u ≤ 1 := u.property.2
    rw [normWindow_apply,normWindow_apply,he _ (mul_le_of_le_one_right (show 0 ≤ R from bot_le) hl)]
  rw [mem_preimage,mem_preimage,hh]

theorem Decided.delay_window (ha : Decided τ A) (ht : Stop τ)
    {T : Set Piece} (hT : MeasurableSet T) (R : ℝ≥0) :
    Decided (delay τ R) (A ∩ (normWindow R ∘ fresh τ) ⁻¹' T) :=
  ha.after ht (normWindow_known hT R).decided

#print axioms Decided.delay_window
#print axioms Stop.after


end
end KiwiLean.P5e.Restart
