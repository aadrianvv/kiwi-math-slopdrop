import KiwiLean.P5d.RestartTail

/-! A finite layer calculation: geometric tails above width u imply
second moment at most 6 u². For up to 2^k variables, a threshold
(k+1)u has the same tail bound. The variables need not be independent. -/
namespace KiwiLean.P5d
open Finset MeasureTheory
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N u k : ℕ} {X : Ω → ℕ}

def Geometric (μ : Measure Ω) (X : Ω → ℕ) (u : ℕ) :=
  ∀ j : ℕ, μ.real {ω | j*u ≤ X ω} ≤ (1/2:ℝ)^j

private def layer (i : ℕ) : ℝ := ((i:ℝ)+1)^2-1

private theorem series_le (N : ℕ) :
    (∑ i ∈ range N, (1/2:ℝ)^(i+1) * (layer (i+1) - layer i)) ≤ 5 := by
  let q (i : ℕ) := (2*(i:ℝ)+5) * (1/2:ℝ)^i
  have he (i : ℕ) : (1/2:ℝ)^(i+1) * (layer (i+1) - layer i) = -(q (i+1)-q i) := by
    unfold q layer
    rw [pow_succ]
    push_cast
    ring
  simp_rw [he]
  rw [sum_neg_distrib,sum_range_sub,neg_sub]
  exact (sub_le_self _ (by unfold q; positivity)).trans_eq (by norm_num [q])

omit [MeasurableSpace Ω] in
private theorem quotient_event (X : Ω → ℕ) (hu : 0 < u) (j : ℕ) :
    {ω | j ≤ X ω/u} = {ω | j*u ≤ X ω} :=
  Set.ext (fun _ ↦ Nat.le_div_iff_mul_le hu)

theorem Geometric.second (hg : Geometric μ X u) (hu : 0 < u)
    (hb : ∀ ω, X ω ≤ N) (hm : ∀ j, MeasurableSet {ω | j ≤ X ω}) :
    (∫ ω, (X ω:ℝ)^2 ∂μ) ≤ 6*(u:ℝ)^2 := by
  let Q (ω : Ω) := X ω/u
  have hQ (ω : Ω) : Q ω ≤ N := (Nat.div_le_self _ _).trans (hb ω)
  have hM (j : ℕ) : MeasurableSet {ω | j ≤ Q ω} := by
    unfold Q
    rw [quotient_event _ hu]
    exact hm _
  have hz : layer 0 = 0 := by norm_num [layer]
  have hl : (∫ ω, layer (Q ω) ∂μ) ≤ 5 := by
    rw [integral_layers μ hQ hM hz]
    refine le_trans (sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right ?_ ?_)) (series_le N)
    · unfold Q
      rw [quotient_event _ hu]
      exact hg _
    · unfold layer
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hi := integrable_layers μ hQ hM hz
  have hi' : Integrable (fun ω ↦ (X ω:ℝ)^2) μ :=
    integrable_layers (φ := fun j ↦ (j:ℝ)^2) μ hb hm (by norm_num)
  calc
    _ ≤ ∫ ω, (u:ℝ)^2 * (layer (Q ω) + 1) ∂μ := by
      apply integral_mono hi' ((hi.add (integrable_const 1)).const_mul _)
      intro ω
      have hj : X ω < (Q ω+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
      have hr : (X ω:ℝ) ≤ ((Q ω:ℝ)+1)*(u:ℝ) := by exact_mod_cast hj.le
      change (X ω:ℝ)^2 ≤ (u:ℝ)^2 * (layer (Q ω) + 1)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2).trans_eq ?_
      unfold layer
      ring
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,
        probReal_univ,one_smul]
      nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (u:ℝ))]

variable {I : Type} [Fintype I] [Nonempty I] {Y : I → Ω → ℕ}

omit [MeasurableSpace Ω] in
theorem sup_event (Y : I → Ω → ℕ) (j : ℕ) :
    {ω | j ≤ univ.sup (fun i ↦ Y i ω)} = ⋃ i, {ω | j ≤ Y i ω} := by
  ext ω
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (fun i ↦ Y i ω)
    exact Set.mem_iUnion.mpr ⟨i,le_trans h he.le⟩
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact le_trans hi (Finset.le_sup (f := fun i ↦ Y i ω) (mem_univ i))

theorem geometric_sup (hc : Fintype.card I ≤ 2^k)
    (hg : ∀ i, Geometric μ (Y i) u) :
    Geometric μ (fun ω ↦ univ.sup (fun i ↦ Y i ω)) ((k+1)*u) := by
  intro j
  by_cases hj : j = 0
  · rw [hj,pow_zero]
    exact measureReal_le_one
  have he : k+j ≤ j*(k+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hj)) _
  rw [← Nat.mul_assoc,sup_event]
  calc
    _ ≤ ∑ i, μ.real {ω | j*(k+1)*u ≤ Y i ω} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, (1/2:ℝ)^(j*(k+1)) := sum_le_sum (fun i _ ↦ hg i _)
    _ = (Fintype.card I:ℝ) * (1/2:ℝ)^(j*(k+1)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (2:ℝ)^k * (1/2:ℝ)^(k+j) :=
      mul_le_mul (by exact_mod_cast hc)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity) (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num

theorem sup_second (hc : Fintype.card I ≤ 2^k) (hu : 0 < u)
    (hb : ∀ i ω, Y i ω ≤ N) (hm : ∀ i j, MeasurableSet {ω | j ≤ Y i ω})
    (hg : ∀ i, Geometric μ (Y i) u) :
    (∫ ω, ((univ.sup (fun i ↦ Y i ω):ℕ):ℝ)^2 ∂μ) ≤ 6*(((k+1:ℕ)*u:ℕ):ℝ)^2 := by
  apply (geometric_sup hc hg).second (N := N) (by positivity)
  · exact fun ω ↦ Finset.sup_le_iff.mpr (fun i _ ↦ hb i ω)
  · intro j
    rw [sup_event]
    exact MeasurableSet.iUnion (fun i ↦ hm i j)

#print axioms Geometric.second
#print axioms geometric_sup
#print axioms sup_second
end
end KiwiLean.P5d
