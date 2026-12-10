import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Wave 2.5: exact analytic inequalities for the clique-expanded-cube block.
The graph-to-block curvature reduction is separate. -/
namespace KiwiLean.Wave2_5Blocks

def degreeParam (k m : ℝ) : ℝ := (k+1)*m-1
noncomputable def threshold (k m : ℝ) : ℝ := (degreeParam k m / k + 1) / 2
noncomputable def a00 (k m : ℝ) : ℝ := (3*k+1)*m/4 + 1/2

private lemma delta_positive {k m : ℝ} (hk : 5 ≤ k) (hm : 2 ≤ m) :
    0 < m-threshold k m := by
  have kpos : 0 < k := by linarith
  have E : m-threshold k m = (k-1)*(m-1)/(2*k) := by
    unfold threshold degreeParam
    field_simp
    ring
  rw [E]
  have kn : 0 < k-1 := by linarith
  have mn : 0 < m-1 := by linarith
  positivity

private lemma polynomial_positive {k : ℝ} (hk : 5 ≤ k) :
    0 < k^3-4*k^2-k+2 := by
  have E : k^3-4*k^2-k+2 = (k-5)^3+11*(k-5)^2+34*(k-5)+22 := by ring
  rw [E]
  have h : 0 ≤ k-5 := by linarith
  positivity

private theorem det_positive {k m : ℝ} (hk : 5 ≤ k) (hm : 2 ≤ m) :
    0 < (a00 k m-threshold k m)*(m-threshold k m)-k*m*(m-1)/4 := by
  have kpos : 0 < k := by linarith
  have E : (a00 k m-threshold k m)*(m-threshold k m)-k*m*(m-1)/4 =
      (m-1)*((k^3-4*k^2-k+2)*m+2*(k-1))/(8*k^2) := by
    unfold a00 threshold degreeParam
    field_simp
    ring
  rw [E]
  have h := polynomial_positive hk
  have hm' : 0 < m-1 := by linarith
  have hk' : 0 < k-1 := by linarith
  positivity

/-- The weighted symmetric two-dimensional block exceeds the conjectural
threshold. The weights are the respective numbers of vertices in the groups. -/
theorem weighted_block_positive {k m x y : ℝ} (hk : 5 ≤ k) (hm : 2 ≤ m)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < (m-1)*(a00 k m-threshold k m)*x^2 -
      k*m*(m-1)*x*y + k*m*(m-threshold k m)*y^2 := by
  let s := m-threshold k m
  let t := a00 k m-threshold k m
  let D := t*s-k*m*(m-1)/4
  have hs : 0 < s := delta_positive hk hm
  have hD : 0 < D := det_positive hk hm
  have kpos : 0 < k := by linarith
  have mpos : 0 < m := by linarith
  have mpos' : 0 < m-1 := by linarith
  change 0 < (m-1)*t*x^2-k*m*(m-1)*x*y+k*m*s*y^2
  have E : (m-1)*t*x^2-k*m*(m-1)*x*y+k*m*s*y^2 =
      (m-1)*D/s*x^2+k*m*s*(y-(m-1)*x/(2*s))^2 := by
    dsimp only [D]
    field_simp
    ring
  rw [E]
  rcases hxy with hx|hy
  · have u : 0 < (m-1)*D/s*x^2 := by positivity
    have v : 0 ≤ k*m*s*(y-(m-1)*x/(2*s))^2 := by positivity
    linarith
  · by_cases hh : x=0
    · subst x
      simpa using (by positivity : 0 < k*m*s*y^2)
    · have u : 0 < (m-1)*D/s*x^2 := by positivity
      have v : 0 ≤ k*m*s*(y-(m-1)*x/(2*s))^2 := by positivity
      linarith

#print axioms weighted_block_positive


private lemma slack_exists {k m : ℝ} (hk : 5 ≤ k) (hm : 2 ≤ m) :
    ∃ t, threshold k m < t ∧ t < m ∧
      0 < (a00 k m-t)*(m-t)-k*m*(m-1)/4 := by
  let T := threshold k m
  let A := a00 k m
  let D := (A-T)*(m-T)-k*m*(m-1)/4
  have sm : 0 < m-T := delta_positive hk hm
  have dpos : 0 < D := det_positive hk hm
  have age : m ≤ A := by
    unfold A a00
    nlinarith
  let b := A+m-2*T
  have bpos : 0 < b := by dsimp [b]; linarith
  let e := min ((m-T)/2) (D/(2*b))
  have ep : 0 < e := by
    unfold e
    exact lt_min (by positivity) (by positivity)
  have e1 : e ≤ (m-T)/2 := min_le_left _ _
  have e2 : e ≤ D/(2*b) := min_le_right _ _
  have e3 := (le_div_iff₀ (by positivity : 0 < 2*b)).mp e2
  refine ⟨T+e,by linarith,by linarith,?_⟩
  change 0 < (A-(T+e))*(m-(T+e))-k*m*(m-1)/4
  have E : (A-(T+e))*(m-(T+e))-k*m*(m-1)/4 = D-e*b+e^2 := by
    dsimp only [D,b]
    ring
  rw [E]
  nlinarith [sq_nonneg e]

noncomputable def lowerEnergy {ι : Type*} [Fintype ι]
    (k m A SA SB : ℝ) (b : ι → ℝ) : ℝ :=
  (3*(k+1)*m/4)*SA + ((k+2)*m/2)*SB -
      A^2/2 - A*(∑ i, b i) - (k/2)*(∑ i, (b i)^2)

/-- A strict margin in the simplified moment form. This avoids an eigenbasis:
ordinary Cauchy–Schwarz on the fibers and the last two-dimensional block
suffice. The theorem does not assume the graph-to-moments step. -/
theorem moment_lower_bound {ι : Type*} [Fintype ι]
    (k m : ℝ) (hk : 5≤k) (hm : 2≤m) (hc : (Fintype.card ι : ℝ)=k) :
    ∃ t, threshold k m < t ∧
      ∀ (A SA SB : ℝ) (b : ι → ℝ), A^2 ≤ (m-1)*SA →
        (∑ i,(b i)^2) ≤ m*SB → t*(SA+SB) ≤ lowerEnergy k m A SA SB b := by
  obtain ⟨t, hlt, htm, hdet⟩ := slack_exists hk hm
  refine ⟨t,hlt,?_⟩
  intro A SA SB b hA hB
  let B := ∑ i, b i
  let BS := ∑ i, (b i)^2
  let CA := 3*(k+1)*m/4
  let CB := (k+2)*m/2
  let α := A/(m-1)
  let β := B/(k*m)
  let s := m-t
  let u := a00 k m-t
  let D := u*s-k*m*(m-1)/4
  have kp : 0 < k := by linarith
  have mp : 0 < m := by linarith
  have mm : 0 < m-1 := by linarith
  have sP : 0 < s := by unfold s; linarith
  have dp : 0 < D := hdet
  have kk : k ≠ 0 := ne_of_gt kp
  have mm' : m ≠ 0 := ne_of_gt mp
  have sm : (m-1) ≠ 0 := ne_of_gt mm
  have km : k*m ≠ 0 := mul_ne_zero kk mm'
  have CApos : 0 ≤ CA-t := by dsimp [CA]; nlinarith
  have CBpos : 0 ≤ CB-t := by dsimp [CB]; nlinarith
  have hAS : A^2/(m-1) ≤ SA := (div_le_iff₀ mm).mpr (by simpa [mul_comm] using hA)
  have hBS : BS/m ≤ SB := (div_le_iff₀ mp).mpr (by simpa [BS,mul_comm] using hB)
  have hC : B^2/k ≤ BS := (div_le_iff₀ kp).mpr (by
    have H := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=b)
    simpa [B,BS,hc,mul_comm] using H)
  have Q : 0 ≤ (m-1)*u*α^2-k*m*(m-1)*α*β+k*m*s*β^2 := by
    have E : (m-1)*u*α^2-k*m*(m-1)*α*β+k*m*s*β^2 =
        (m-1)*D/s*α^2+k*m*s*(β-(m-1)*α/(2*s))^2 := by
      dsimp only [D]
      field_simp
      ring
    rw [E]
    positivity
  have idn : lowerEnergy k m A SA SB b - t*(SA+SB) =
      (CA-t)*(SA-A^2/(m-1))+(CB-t)*(SB-BS/m)+s/m*(BS-B^2/k)+
        ((m-1)*u*α^2-k*m*(m-1)*α*β+k*m*s*β^2) := by
    unfold lowerEnergy u a00 α β s CA CB
    change CA*SA+CB*SB-A^2/2-A*B-(k/2)*BS-t*(SA+SB)=_
    unfold CA CB
    field_simp
    ring
  apply sub_nonneg.mp
  rw [idn]
  have x := mul_nonneg CApos (sub_nonneg.mpr hAS)
  have y := mul_nonneg CBpos (sub_nonneg.mpr hBS)
  have z := mul_nonneg (show 0≤s/m by positivity) (sub_nonneg.mpr hC)
  linarith

#print axioms moment_lower_bound

end KiwiLean.Wave2_5Blocks
