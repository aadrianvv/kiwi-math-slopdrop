import KiwiLean.P5e.HorizonCells

/-! Forget anchors but retain every unit gap. After normalization to
the unit interval we take one in every logarithmically many steps. -/
namespace KiwiLean.P5e.Bonus
open KiwiLean.P5d Real
open scoped NNReal
noncomputable section

def RewardWitness (x : ℝ≥0 → VectorD 2) (T : ℝ) (n : ℕ) : Prop :=
  ∃ t : ℕ → ℝ≥0, (∀ i ≤ n, (t i:ℝ) ≤ T) ∧ (∀ i < n, t i ≤ t (i+1)) ∧
    ∀ i < n, ∀ r, x (t i) r + 1 ≤ x (t (i+1)) r

def Rescaled (x : ℝ≥0 → VectorD 2) (N : ℕ) (w : WalkPath 2) : Prop :=
  ∀ (t : ℝ≥0) (u : ↥unitInterval), (t:ℝ) = N * (u:ℝ) →
    w u = (√N)⁻¹ • x t

variable {N n : ℕ} {T : ℝ} {w : WalkPath 2} {x : ℝ≥0 → VectorD 2}

theorem RewardWitness.normalize (h : RewardWitness x T n)
    (hN : 0 < N) (ht : T ≤ N) (hw : Rescaled x N w) :
    ∃ u : ℕ → ↥unitInterval, ∀ i j, i ≤ j → j ≤ n → u i ≤ u j ∧
      ∀ r, (j:ℝ)-i ≤ √N * (w (u j) r - w (u i) r) := by
  obtain ⟨t,ht',ho,hg⟩ := h
  have hn : (0:ℝ) < N := by positivity
  have hu (i : ℕ) (hi : i ≤ n) : ∃ u : ↥unitInterval, (t i:ℝ) = N * (u:ℝ) := by
    refine ⟨⟨(t i:ℝ)/N,by positivity,(div_le_one hn).mpr ((ht' i hi).trans ht)⟩,?_⟩
    exact (mul_div_cancel₀ _ hn.ne').symm
  choose! u hu using hu
  refine ⟨u,fun i j hij hj ↦ ?_⟩
  have hi := hij.trans hj
  have hd : t i ≤ t j ∧ ∀ r, (j:ℝ) - i ≤ x (t j) r - x (t i) r := by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,fun _ ↦ by simp⟩
    | succ j _ ih =>
      have h := ih (by omega)
      refine ⟨h.1.trans (ho j hj),fun r ↦ ?_⟩
      rw [Nat.cast_succ]
      linarith only [h.2 r,hg j hj r]
  constructor
  · have hh : (t i:ℝ) ≤ t j := hd.1
    rw [hu i hi,hu j hj] at hh
    change (u i:ℝ) ≤ (u j:ℝ)
    exact le_of_mul_le_mul_left hh hn
  · intro r
    rw [hw _ _ (hu i hi),hw _ _ (hu j hj)]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_inv_cancel_left₀ (by positivity : √N ≠ 0)]
    exact hd.2 r

theorem RewardWitness.count_le (h : RewardWitness x T n)
    (hN : 0 < N) (ht : T ≤ N) (hw : Rescaled x N w) (hb : w ∉ rough N) :
    (n:ℝ) ≤ (24*log N+1) * (P5d.count N w:ℝ) := by
  obtain ⟨u,hu⟩ := h.normalize hN ht hw
  let L := ⌊24*log N⌋₊+1
  have hl : 0 < L := Nat.succ_pos _
  have hn : (0:ℝ) < N := by positivity
  have hL : 24*log N < L := by
    rw [show (L:ℝ) = ⌊24*log N⌋₊+(1:ℝ) by simp [L]]
    exact Nat.lt_floor_add_one _
  have hc : n/L+1 ≤ P5d.count N w := by
    apply spaced_count hN w (fun i ↦ u (i*L))
    intro i j hij hj
    have hij' : i*L + L ≤ j*L := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right L (show i+1 ≤ j from hij)
    have hj' : j*L ≤ n := (Nat.le_div_iff_mul_le hl).mp (by omega)
    obtain ⟨hle,hgap⟩ := hu (i*L) (j*L) (by omega) hj'
    have hdiff : (L:ℝ) ≤ (↑(j*L:ℕ):ℝ) - (↑(i*L:ℕ):ℝ) := by
      rw [le_sub_iff_add_le',← Nat.cast_add]
      exact Nat.cast_le.mpr hij'
    have hp : 0 < √N := by positivity
    refine ⟨hle,?_,fun r ↦ sub_nonneg.mp
      (nonneg_of_mul_nonneg_right ((Nat.cast_nonneg L).trans (hdiff.trans (hgap r))) hp)⟩
    by_contra! hsmall
    have h' : dist (w (u (i*L))) (w (u (j*L))) ≤ 24*log N / √N := by
      by_contra! hbad
      apply hb
      refine ⟨u (i*L),u (j*L),?_,hbad⟩
      rwa [show ((N-1:ℕ):ℝ)+1 = N by exact_mod_cast (show N-1+1 = N by omega)]
    have hh := (dist_le_pi_dist _ _ (0 : Fin 2)).trans h'
    rw [Real.dist_eq,abs_sub_comm,le_div_iff₀ hp,mul_comm _ (√N)] at hh
    exact hL.not_ge (hdiff.trans ((hgap 0).trans
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans hh)))
  have he : n < L * P5d.count N w := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hl).mp hc
  refine (show (n:ℝ) ≤ L*(P5d.count N w:ℝ) by exact_mod_cast he.le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N from hN))
  unfold L
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

#print axioms RewardWitness.count_le
end
end KiwiLean.P5e.Bonus
