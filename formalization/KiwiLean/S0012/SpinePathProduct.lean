import KiwiLean.S0012.SpineReverseProduct

/-! Exact product moments of the reverse innovations along the actual
finite limit-uniform path. Iterating this integral identity replaces any
need to axiomatize a reversed Markov path-space. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def spinePathProduct (w : Tree→ℝ) (m : ℝ≥0∞) (f : Tree→ℝ≥0∞) (g : ℝ→ℝ≥0∞) : ℕ→Tree→ℝ≥0∞
  | 0,T => f T
  | n+1,T => ∑ i∈Finset.range (T []),
      (ENNReal.ofReal (w (forest [] T i))/(m*ENNReal.ofReal (w T)))*
      (spinePathProduct w m f g n (forest [] T i)*g (sideWeight w (T []) i (forest [] T)))

theorem measurable_spinePathProduct (w : Tree→ℝ) (hw : Measurable w) (m : ℝ≥0∞)
    (f : Tree→ℝ≥0∞) (hf : Measurable f) (g : ℝ→ℝ≥0∞) (hg : Measurable g) (n : ℕ) :
    Measurable (spinePathProduct w m f g n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    let F (k : ℕ) (T : Tree) := ∑ i∈Finset.range k,
      (ENNReal.ofReal (w (forest [] T i))/(m*ENNReal.ofReal (w T)))*
      (spinePathProduct w m f g n (forest [] T i)*g (sideWeight w k i (forest [] T)))
    have hF (k : ℕ) : Measurable (F k) := Finset.measurable_sum _ fun i _=>by
      have h := (measurable_pi_apply i).comp (measurable_forest [])
      exact ((hw.comp h).ennreal_ofReal.div (measurable_const.mul hw.ennreal_ofReal)).mul
        ((ih.comp h).mul ((hg.comp (measurable_sideWeight w hw k i)).comp (measurable_forest [])))
    have E (T : Tree) : spinePathProduct w m f g (n+1) T=∑' k : ℕ,if T []=k then F k T else 0 := by
      rw [tsum_eq_single (T [])]
      · simp [spinePathProduct,F]
      · intro k hk; simp [Ne.symm hk]
    rw [show spinePathProduct w m f g (n+1)=(fun T => ∑' k : ℕ,if T []=k then F k T else 0) from funext E]
    exact Measurable.tsum fun k=>(hF k).ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const) measurable_const

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def innovationMoment (w : Tree→ℝ) (m : ℝ≥0∞) (g : ℝ→ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ,ν {k}*∑ i∈Finset.range k,(∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν)/m

theorem spine_path_product_factor (w : Tree→ℝ) (hw : Measurable w)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (m : ℝ≥0∞) (hm : m≠0) (hmf : m≠∞)
    (f : Tree→ℝ≥0∞) (hf : Measurable f)
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) (n : ℕ) :
    ∫⁻ T,spinePathProduct w m f g n T ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) =
      (∫⁻ T,f T ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)))*(innovationMoment ν w m g)^n := by
  induction n with
  | zero => simp [spinePathProduct]
  | succ n ih =>
    rw [show (fun T => spinePathProduct w m f g (n+1) T)=
      (fun T => ∑ i∈Finset.range (T []),
        (ENNReal.ofReal (w (forest [] T i))/(m*ENNReal.ofReal (w T)))*
        (spinePathProduct w m f g n (forest [] T i)*g (sideWeight w (T []) i (forest [] T)))) from rfl]
    rw [reverse_spine_product ν w hw hwp m hm hmf (spinePathProduct w m f g n)
      (measurable_spinePathProduct w hw m f hf g hg n) g hg,ih]
    change ((∫⁻ T,f T ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)))*(innovationMoment ν w m g)^n)*(innovationMoment ν w m g)=_
    rw [pow_succ,mul_assoc]

#print axioms spine_path_product_factor
end
end KiwiLean.S0012
