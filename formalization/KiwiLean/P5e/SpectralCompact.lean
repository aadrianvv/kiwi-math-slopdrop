import KiwiLean.P5e.SpectralOrbit
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! A positive eigenvector from a normalized delayed compact orbit.
In our application the operator shrinks the spatial variable by 2 and
the functional averages over a fixed ball. -/
namespace KiwiLean.P5e.Cone.Mellin
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem residual {D : E →L[ℝ] E} {L : E →L[ℝ] ℝ}
    {u : ℕ → E} {a : ℕ → ℝ} (hd : ∀ i, D (u i) = u (i+1))
    (hl : ∀ i, L (u i) = a i) (ha : ∀ i, 0 < a i)
    {r s ε M : ℝ} {n : ℕ} (he : 0 < ε) (hr : r ≤ 2)
    (hs : 0 < s) (hsr : s < r) (hrs : r < s*(1+ε))
    (hm : 0 < mass a s n) (hb : 1 + a 0 + ‖u 1‖ < ε * mass a s n)
    (ht : a n/s^n ≤ ε * mass a s n)
    (hn : ‖(a n)⁻¹ • u (n+1)‖ ≤ M) (hy : ‖normed u a s n‖ ≤ M) :
    ‖D (normed u a s n) - r • normed u a s n‖ + |L (normed u a s n) - r| ≤
      (4*M+6)*ε + 2*ε := by
  let y := normed u a s n
  let m := mass a s n
  have hs' := hsr.le.trans hr
  have hdr : r-s ≤ 2*ε := by
    linarith only [hrs,mul_le_mul_of_nonneg_right hs' he.le]
  have h₀ := ha 0
  have hₙ := ha n
  have hz : ‖(s^n)⁻¹ • u (n+1)‖ ≤ ε*m*M := by
    have hh : (s^n)⁻¹ • u (n+1) = (a n/s^n) • ((a n)⁻¹ • u (n+1)) := by
      rw [smul_smul,show a n/s^n*(a n)⁻¹ = (s^n)⁻¹ by field_simp]
    rw [hh,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul ht hn (norm_nonneg _) (by positivity)
  have hd' : ‖D y - s • y‖ ≤ 2*ε*(M+1) := by
    unfold y
    rw [scale_error hd hs,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hs.le,inv_mul_le_iff₀ hm]
    refine (mul_le_mul hs' (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    unfold m at hz
    linarith only [hz,hb,h₀]
  have hl' : |L y - s| ≤ 4*ε := by
    unfold y
    rw [mass_error hl hs hm,abs_div,abs_of_pos hm,abs_mul,abs_of_pos hs,
      div_le_iff₀ hm]
    have hh := abs_sub (a n/s^n) (a 0)
    rw [abs_of_pos (by positivity : 0 < a n/s^n),abs_of_pos h₀] at hh
    refine (mul_le_mul hs' hh (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [ht,hb,norm_nonneg (u 1)]
  have he' : ‖s • y - r • y‖ ≤ 2*ε*M := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm,abs_of_pos (sub_pos.mpr hsr)]
    exact mul_le_mul hdr hy (norm_nonneg _) (by positivity)
  change ‖D y - r • y‖ + |L y - r| ≤ _
  rw [← sub_add_sub_cancel (D y) (s • y) (r • y),← sub_add_sub_cancel (L y) s r]
  refine (add_le_add (norm_add_le _ _) (abs_add_le _ _)).trans ?_
  rw [abs_sub_comm s r,abs_of_pos (sub_pos.mpr hsr)]
  linarith only [hd',hl',he',hdr]

/-- A compact convex set containing the normalized delayed orbit contains
a nonzero eigenvector, even if the original orbit accumulates at zero. -/
theorem compact_eigen {D : E →L[ℝ] E} {L : E →L[ℝ] ℝ}
    {u : ℕ → E} {a : ℕ → ℝ} (hd : ∀ i, D (u i) = u (i+1))
    (hl : ∀ i, L (u i) = a i) {q c C : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hlo : ∀ i : ℕ, c*q^i ≤ a i) (hhi : ∀ i, a i ≤ C)
    {S : Set E} (hS : IsCompact S) (hv : Convex ℝ S)
    (hu : ∀ i, (a i)⁻¹ • u (i+1) ∈ S) :
    ∃ r : ℝ, q ≤ r ∧ ∃ x ∈ S, D x = r • x ∧ L x = r := by
  have ha (i : ℕ) : 0 < a i := lt_of_lt_of_le (by positivity) (hlo i)
  obtain ⟨r,hqr,hr,hw⟩ := approximate_ratio (fun i ↦ (ha i).le) hq hc hlo hhi
  let g := fun x ↦ ‖D x - r • x‖ + |L x - r|
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn ⟨_,hu 0⟩ hg.continuousOn
  refine ⟨r,hqr,x,hx,?_⟩
  suffices hh : g x ≤ 0 by
    unfold g at hh
    exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hh,abs_nonneg (L x-r)])),
      sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hh,norm_nonneg (D x-r • x)]))⟩
  by_contra! h
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (f := fun z ↦ z) continuous_id.continuousOn
  have hm := (norm_nonneg x).trans (hM x hx)
  let ε := g x / (4*M+9)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε*(4*M+9) = g x := div_mul_cancel₀ _ (by positivity)
  have h₀ := ha 0
  obtain ⟨s,hs,hsr,hrs,n,hb,ht⟩ := hw ε he ((1+a 0+‖u 1‖)/ε) (by positivity)
  have hp := lt_trans (by positivity : 0 < (1+a 0+‖u 1‖)/ε) hb
  rw [div_lt_iff₀ he,mul_comm (mass a s n)] at hb
  have hy := normed_mem hv hu ha hs hp
  have ht' := residual hd hl ha he hr hs hsr hrs hp hb ht (hM _ (hu n)) (hM _ hy)
  have hh : g x ≤ (4*M+6)*ε + 2*ε := (hmin hy).trans ht'
  linarith only [hh,he,he']

#print axioms compact_eigen
end
end KiwiLean.P5e.Cone.Mellin
