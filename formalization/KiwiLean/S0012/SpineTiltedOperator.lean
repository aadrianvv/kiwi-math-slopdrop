import KiwiLean.S0012.SpineStrictCutoff
import Mathlib.Tactic.Linarith

/-! Iterated literal block-spine averages with a weight t on the good
complement of D. The true L² bound is exponentially contracting. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def tiltedBlock (w : Tree→ℝ) (D : Set Tree) (n : ℕ) (t : ℝ) (f : Tree→ℝ) :=
  spineAverageReal w (D.indicator f + t • Dᶜ.indicator f) n

def tiltedBlocks (w : Tree→ℝ) (D : Set Tree) (n : ℕ) (t : ℝ) : ℕ→Tree→ℝ
  | 0 => fun _=>1
  | j+1 => tiltedBlock w D n t (tiltedBlocks w D n t j)

theorem measurable_tiltedBlock (w : Tree→ℝ) (hw : Measurable w)
    (D : Set Tree) (hD : MeasurableSet D) (n : ℕ) (t : ℝ) (f : Tree→ℝ) (hf : Measurable f) :
    Measurable (tiltedBlock w D n t f) := by
  let g:=D.indicator f + t • Dᶜ.indicator f
  have hg : Measurable g := (hf.indicator hD).add ((hf.indicator hD.compl).const_smul t)
  exact (measurable_generationTestReal n (hw.mul hg)).div (measurable_generationTestReal n hw)

theorem measurable_tiltedBlocks (w : Tree→ℝ) (hw : Measurable w)
    (D : Set Tree) (hD : MeasurableSet D) (n : ℕ) (t : ℝ) (j : ℕ) :
    Measurable (tiltedBlocks w D n t j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact measurable_tiltedBlock w hw D hD n t _ ih

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
theorem literal_tilted_norm (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (m : ℝ) (hm : 1<m) (hmean : offspringMean ν=ENNReal.ofReal m)
    (n : ℕ) (hSum : ∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T)
    (D : Set Tree) (hD : MeasurableSet D) (ρ t : ℝ) (_hρ : 0≤ρ) (ht : 0≤t)
    (hContract : ∀ f : Tree→ℝ, Measurable f→MemLp f 2 (spineLaw ν (fun U=>ENNReal.ofReal (w U)))→
      MemLp (spineAverageReal w (D.indicator f) n) 2 (spineLaw ν (fun U=>ENNReal.ofReal (w U))) ∧
        lpNorm (spineAverageReal w (D.indicator f) n) 2 (spineLaw ν (fun U=>ENNReal.ofReal (w U)))≤
        ρ*lpNorm f 2 (spineLaw ν (fun U=>ENNReal.ofReal (w U)))) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    ∀ f : Tree→ℝ, Measurable f→MemLp f 2 Q→
      MemLp (tiltedBlock w D n t f) 2 Q ∧
        lpNorm (tiltedBlock w D n t f) 2 Q≤(ρ+t)*lpNorm f 2 Q := by
  dsimp only
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  intro f hf hfLp
  have hD' := hContract f hf hfLp
  let g:=Dᶜ.indicator f
  have hg : Measurable g := hf.indicator hD.compl
  have hgLp : MemLp g 2 Q := hfLp.indicator hD.compl.nullMeasurableSet
  have hgN : lpNorm g 2 Q≤lpNorm f 2 Q := by
    rw [←toReal_eLpNorm,←toReal_eLpNorm]
    exact (ENNReal.toReal_le_toReal hgLp.eLpNorm_ne_top hfLp.eLpNorm_ne_top).mpr (eLpNorm_indicator_le f hD.compl.nullMeasurableSet)
  have hc:=actual_spine_L2_contraction ν w g hw hg m (zero_lt_one.trans hm) n hmean hWp hwp hSum hgLp
  have e : tiltedBlock w D n t f=spineAverageReal w (D.indicator f) n+t • spineAverageReal w g n := by
    unfold tiltedBlock
    rw [spine_real_add,spine_real_smul]
  rw [e]
  refine ⟨hD'.1.add (hc.1.const_smul t),?_⟩
  calc
    _ ≤ lpNorm (spineAverageReal w (D.indicator f) n) 2 Q+lpNorm (t • spineAverageReal w g n) 2 Q :=
      lpNorm_add_le hD'.1 (by norm_num)
    _ ≤ ρ*lpNorm f 2 Q+t*lpNorm f 2 Q := by
      rw [lpNorm_const_smul,Real.norm_of_nonneg ht]
      exact add_le_add hD'.2 (mul_le_mul_of_nonneg_left (hc.2.trans hgN) ht)
    _ = _ := by ring

theorem literal_tilted_iteration (Q : Measure Tree) [IsProbabilityMeasure Q]
    (w : Tree→ℝ) (hw : Measurable w) (D : Set Tree) (hD : MeasurableSet D)
    (n : ℕ) (ρ t : ℝ) (hρ : 0≤ρ) (ht : 0≤t)
    (hContract : ∀ f : Tree→ℝ, Measurable f→MemLp f 2 Q→
      MemLp (tiltedBlock w D n t f) 2 Q ∧
        lpNorm (tiltedBlock w D n t f) 2 Q≤(ρ+t)*lpNorm f 2 Q) :
    ∀ j : ℕ, MemLp (tiltedBlocks w D n t j) 2 Q ∧
      lpNorm (tiltedBlocks w D n t j) 2 Q≤(ρ+t)^j := by
  intro j
  induction j with
  | zero => simp [tiltedBlocks,memLp_const,lpNorm_const]
  | succ j ih =>
    have H:=hContract _ (measurable_tiltedBlocks w hw D hD n t j) ih.1
    refine ⟨H.1,H.2.trans ?_⟩
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left ih.2 (add_nonneg hρ ht)

#print axioms literal_tilted_norm
#print axioms literal_tilted_iteration
end
end KiwiLean.S0012
