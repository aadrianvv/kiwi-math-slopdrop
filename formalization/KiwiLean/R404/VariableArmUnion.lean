import KiwiLean.R404.VariableArmSum
import KiwiLean.R404.VariableRusso

/-! Vary the common bias on a union of squares. A point belonging to
several squares contributes only once to the Russo derivative. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory Pivotal PeriodicPlateau
open scoped Classical

def armSquares (centers : Finset Site) (k : ℕ) :=
  centers.biUnion fun z => (finite_boxAround z k).toFinset

@[simp] theorem mem_armSquares {centers : Finset Site} {i : Site} {k : ℕ} :
    i ∈ armSquares centers k ↔ ∃ z ∈ centers, i ∈ boxAround z k := by
  simp [armSquares]

private theorem armSquares_sum (centers : Finset Site) (k : ℕ) (g : Site → ℝ)
    (pos : ∀ i, 0 ≤ g i) :
    (∑ i ∈ armSquares centers k, g i) ≤
      ∑ z ∈ centers, ∑ i ∈ (finite_boxAround z k).toFinset, g i := by
  induction centers using Finset.induction_on with
  | empty => simp [armSquares]
  | @insert z U out ih =>
    let B := (finite_boxAround z k).toFinset
    have eq : armSquares (insert z U) k = B ∪ armSquares U k := by
      ext i
      simp [B]
    rw [eq,Finset.sum_insert out]
    have nonneg : 0 ≤ ∑ i ∈ B ∩ armSquares U k, g i := Finset.sum_nonneg fun i _ => pos i
    apply (le_add_of_nonneg_right nonneg).trans
    rw [Finset.sum_union_inter]
    exact add_le_add le_rfl ih

variable {R A : ℝ} {S : Set Site} {E : Set Config}

theorem variable_union_sum (centers : Finset Site) {k : ℕ} (kp : 1 ≤ k) (kr : (k:ℝ) ≤ R)
    {p q : Bias} (f : Site → Bias) (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (low : unitInterval.symm p ≤ q) (high : q ≤ p) (A1 : 1 ≤ A)
    (prices : TagPrices p R A) (inner : TagPrices q R A)
    (extract : ∀ i ∈ armSquares centers k, pivotal E i ⊆ {ω | FourBox ω i k}) :
    (∑ i ∈ armSquares centers k, (variableLaw (varyOn (armSquares centers k) f q)).real
      (pivotal E i)) ≤ centers.card * (variableArmCoeff A * (k:ℝ)^(3/4:ℝ)) := by
  let g := varyOn (armSquares centers k) f q
  let cost := fun i => (variableLaw g).real {ω | FourBox ω i k}
  have guard (x : Site) : unitInterval.symm p ≤ g x ∧ g x ≤ p := by
    unfold g varyOn
    split
    · exact ⟨low,high⟩
    exact bound x
  have one (z : Site) (hz : z ∈ centers) :
      (∑ i ∈ (finite_boxAround z k).toFinset, cost i) ≤ variableArmCoeff A * (k:ℝ)^(3/4:ℝ) :=
    variable_four_sum A1 prices inner guard z kp kr (fun x hx =>
      ite_eq_left (mem_armSquares.mpr ⟨z,hz,hx⟩))
  apply (Finset.sum_le_sum (fun i hi => measureReal_mono (μ:=variableLaw g) (extract i hi))).trans
  apply (armSquares_sum centers k cost (fun _ => measureReal_nonneg)).trans
  exact (Finset.sum_le_sum one).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem variable_union_diff (centers : Finset Site) {k : ℕ} (kp : 1 ≤ k) (kr : (k:ℝ) ≤ R)
    (u v : Bias) (uv : u ≤ v) (lo : unitInterval.symm v ≤ u)
    (f : Site → Bias) (bound : ∀ x, unitInterval.symm v ≤ f x ∧ f x ≤ v)
    (A1 : 1 ≤ A) (prices : ∀ q : Bias, u ≤ q → q ≤ v → TagPrices q R A)
    (fin : S.Finite) (loc : Pivotal.ReadsSites S E) (inc : IncreasingColors E)
    (extract : ∀ i ∈ armSquares centers k, pivotal E i ⊆ {ω | FourBox ω i k}) :
    (variableLaw (varyOn (armSquares centers k) f v)).real E -
      (variableLaw (varyOn (armSquares centers k) f u)).real E ≤
    ((v:ℝ)-u) * (centers.card * (variableArmCoeff A * (k:ℝ)^(3/4:ℝ))) := by
  rcases uv.eq_or_lt with rfl|lt
  · simp
  obtain ⟨q,hq,eq⟩ := variable_diff_russo (armSquares centers k) f fin loc inc u v lt
  have left : u ≤ q := hq.1.le
  have right : q ≤ v := hq.2.le
  rw [eq]
  exact mul_le_mul_of_nonneg_left (variable_union_sum centers kp kr f bound (lo.trans left)
    right A1 (prices v lt.le le_rfl) (prices q left right) extract) (sub_nonneg.mpr lt.le)

#print axioms variable_union_diff
end KiwiLean.R404.Triangular.GPSMarks
