import KiwiLean.S0005.CutGerm

/-! # Harmonic sums for pairs of observations on exponential scales -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Set
set_option autoImplicit false

def coeffAt (i : ℕ) : ℝ := 1/((i:ℝ)+1)
def partialH (n : ℕ) := ∑ i ∈ Finset.range n, coeffAt i

theorem coeffAt_pos (i : ℕ) : 0 < coeffAt i := by unfold coeffAt; positivity

theorem partialH_mono : Monotone partialH := by
  intro n m h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => (coeffAt_pos i).le

theorem partialH_large (b : ℝ) : ∃ n : ℕ, b < partialH n := by
  have grow (k : ℕ) : (k:ℝ)/2 ≤ partialH (2^k) := by
    induction k with
    | zero => simp [partialH,coeffAt]
    | succ k ih =>
      let N := 2^k
      have pn : (0:ℝ) < N := by unfold N; positivity
      have block : 1/2 ≤ ∑ j ∈ Finset.range N, coeffAt (N+j) := by
        calc
          _ = ∑ _j ∈ Finset.range N, 1/(2*(N:ℝ)) := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            field_simp
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j hj
            unfold coeffAt
            have e : (j:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
            rw [Nat.cast_add]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [pow_succ,mul_two,partialH,Finset.sum_range_add]
      change _ ≤ partialH (2^k) + ∑ j ∈ Finset.range N, coeffAt (N+j)
      push_cast
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2*b)
  exact ⟨_,lt_of_lt_of_le (by linarith : b < (k:ℝ)/2) (grow k)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : ℕ → Set Ω} {c C : ℝ}

theorem first_large (cp : 0 < c)
    (lo : ∀ i, c * coeffAt i ≤ μ.real (E i)) (m : ℕ) :
    ∃ n : ℕ, 0 < partialH n ∧ c/2 * partialH n ≤
      ∑ i : Fin n, μ.real (E (m+i)) := by
  obtain ⟨n,l⟩ := partialH_large (2*partialH m)
  have z : 0 ≤ partialH m := Finset.sum_nonneg fun i _ => (coeffAt_pos i).le
  refine ⟨n,by linarith,?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.real (E (m+i))) n]
  apply le_trans _ (Finset.sum_le_sum fun i _ => lo (m+i))
  rw [← Finset.mul_sum]
  have e := partialH_mono (Nat.le_add_left n m)
  unfold partialH at e
  rw [Finset.sum_range_add] at e
  change partialH n ≤ partialH m + _ at e
  apply le_trans (le_of_eq (show c/2*partialH n = c*(partialH n/2) by ring))
  exact mul_le_mul_of_nonneg_left (by linarith) cp.le

theorem harmonic_row {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i ≤ j then coeffAt (j.val-i.val) else 0) ≤ partialH n := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (fun j : Fin n => j.val-i.val)
  · intro j hj k hk eq
    have lj := (Finset.mem_filter.mp hj).2
    have lk := (Finset.mem_filter.mp hk).2
    change j.val-i.val = k.val-i.val at eq
    omega
  · apply Finset.image_subset_iff.mpr
    intro j _
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le ..) j.isLt)
  · exact fun _ _ => le_rfl
  · exact fun j _ _ => (coeffAt_pos j).le

theorem pair_sum (Cp : 0 < C)
    (pair : ∀ i j : ℕ, i ≤ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * coeffAt (j-i))
    (m n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, μ.real (E (m+i) ∩ E (m+j))) ≤
      2 * C * (∑ i : Fin n, μ.real (E (m+i))) * partialH n := by
  let f (i j : Fin n) :=
    C * μ.real (E (m+i)) * (if i ≤ j then coeffAt (j.val-i.val) else 0)
  have nn (i j : Fin n) : 0 ≤ f i j := by
    unfold f
    apply mul_nonneg (by positivity)
    split
    · exact (coeffAt_pos _).le
    · exact le_rfl
  have cmp (i j : Fin n) (le : i ≤ j) :
      μ.real (E (m+i) ∩ E (m+j)) ≤ f i j := by
    simp only [f,ite_eq_left le]
    simpa only [show m+j.val-(m+i.val) = j.val-i.val by omega] using pair _ _ (Nat.add_le_add_left (show i.val ≤ j.val from le) m)
  have g : (∑ i, ∑ j, f i j) ≤ C * (∑ i : Fin n, μ.real (E (m+i))) * partialH n := by
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (harmonic_row i) (by positivity)
  have sym : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  apply le_trans (b:=∑ i, ∑ j, (f i j + f j i))
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases le_total i j with l | l
    · exact (cmp i j l).trans (le_add_of_nonneg_right (nn j i))
    rw [inter_comm]
    exact (cmp j i l).trans (le_add_of_nonneg_left (nn i j))
  simp only [Finset.sum_add_distrib,sym]
  linarith

#print axioms pair_sum
#print axioms first_large
#print axioms harmonic_row
end KiwiLean.S0005.Cut
