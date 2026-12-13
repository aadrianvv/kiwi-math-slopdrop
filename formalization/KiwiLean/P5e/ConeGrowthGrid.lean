import KiwiLean.P5e.ConeRounded
import KiwiLean.P5e.ConeGrowthWitness
import KiwiLean.P5e.DirectMesh

/-! Scale a cone reward to the unit time interval. Striding by just
more than 104a log N leaves a positive interior slack in every pair. -/
namespace KiwiLean.P5e.KOrder
open KiwiLean.P5d KiwiLean.P5e.Squash Real
open KiwiLean.P5e.Bonus (meshMargin meshSteps)
open scoped NNReal
noncomputable section

variable {d n N : ℕ} {K : Set (VectorD d)} {v : VectorD d} {T H a : ℝ}
    {x : RestartD.Path d}

def window (N : ℕ) (x : RestartD.Path d) := RestartD.normWindow ⟨N,Nat.cast_nonneg _⟩ x

theorem AnchoredWitness.normalize (h : AnchoredWitness K v x T n)
    (hk : Pointed K) (hv : v ∈ interior K) (hN : 0 < N) (ht : T ≤ N) :
    ∃ u : ℕ → ↥unitInterval, ∀ i j, i ≤ j → j ≤ n → u i ≤ u j ∧
      ∀ g : ℝ, g < (j:ℝ)-i → Buffer K v ((√N)⁻¹*g) (window N x (u i)) (window N x (u j)) := by
  obtain ⟨t,ht',ho,hg⟩ := h
  have hn : (0:ℝ) < N := by positivity
  have hu (i : ℕ) (hi : i ≤ n) : ∃ u : ↥unitInterval, (t i:ℝ) = N * (u:ℝ) := by
    refine ⟨⟨(t i:ℝ)/N,by positivity,(div_le_one hn).mpr ((ht' i hi).trans ht)⟩,?_⟩
    exact (mul_div_cancel₀ _ hn.ne').symm
  choose! u hu using hu
  have hw (i : ℕ) (hi : i ≤ n) : window N x (u i) = (√N)⁻¹ • x (t i) := by
    let r : ℝ≥0 := ⟨(N:ℝ),Nat.cast_nonneg N⟩
    have e : t i = r * RestartD.time (u i) := by
      apply NNReal.eq
      exact hu i hi
    rw [e]
    rfl
  refine ⟨u,fun i j hij hj ↦ ?_⟩
  have hi := hij.trans hj
  have hd : t i ≤ t j ∧ x (t j) - x (t i) - ((j:ℝ)-i) • v ∈ K := by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,by simpa only [sub_self,zero_smul] using hk.zero⟩
    | succ j _ ih =>
      have h := ih (by omega)
      refine ⟨h.1.trans (ho j hj),?_⟩
      convert hk.add_mem h.2 (hg j hj) using 1
      rw [Nat.cast_succ,sub_smul,add_smul,one_smul,sub_smul]
      abel
  constructor
  · have hh : (t i:ℝ) ≤ t j := hd.1
    rw [hu i hi,hu j hj] at hh
    change (u i:ℝ) ≤ (u j:ℝ)
    exact le_of_mul_le_mul_left hh hn
  · intro g h
    rw [hw i hi,hw j hj]
    refine Buffer.scale ?_ hk (by positivity)
    unfold Buffer
    convert hk.inner_add (hk.inner_scale hv (sub_pos.mpr h)) hd.2 using 1
    rw [sub_smul]
    abel

theorem AnchoredWitness.grid (h : AnchoredWitness K v x T n)
    (hk : Pointed K) (hv : v ∈ interior K) (h0 : v ≠ 0) (ha : 1 ≤ a)
    (hu : AdmitsUnit K (a • v)) (hN : 1 < N) (ht : T ≤ N)
    (hb : window N x ∉ badMesh (N-1) (6*meshMargin N)) (hn : H/8 ≤ n) :
    meshSample (N-1) (window N x) ∈
      gridGap K (a • v) (N-1) (meshSteps N (H/a)) (14*meshMargin N) := by
  have hn' : 0 < N := by omega
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have he := zero_lt_one.trans_le ha
  obtain ⟨u,hu'⟩ := h.normalize hk hv hn' ht
  let L := ⌊a*(104*log N)⌋₊+1
  have hL : 0 < L := Nat.succ_pos _
  have hL' : a*(104*log N) < (L:ℝ) := by
    rw [show (L:ℝ) = ⌊a*(104*log N)⌋₊+(1:ℝ) by simp [L]]
    exact Nat.lt_floor_add_one _
  have hm : 0 < meshMargin N := by unfold meshMargin; positivity
  refine rounded_buffer hk hu (smul_ne_zero he.ne' h0) hm hb (fun i ↦ u (i*L)) ?_
  intro i j hij hj
  have hj' : j*L ≤ n := by
    change j < ⌈H/a / (8*(104*log N+1))⌉₊ at hj
    have hh := Nat.lt_ceil.mp hj
    rw [lt_div_iff₀ (by positivity),lt_div_iff₀ he] at hh
    have hL₁ : (L:ℝ) ≤ a*(104*log N+1) := by
      unfold L
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact add_le_add (Nat.floor_le (by positivity)) ha
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hL₁ (Nat.cast_nonneg (α := ℝ) j),hh,hn]
  have hi : i*L + L ≤ j*L := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right L (show i+1 ≤ j from hij)
  obtain ⟨hle,hg⟩ := hu' (i*L) (j*L) (by omega) hj'
  have hdiff : (L:ℝ) ≤ (↑(j*L:ℕ):ℝ) - (↑(i*L:ℕ):ℝ) := by
    rw [le_sub_iff_add_le',← Nat.cast_add]
    exact Nat.cast_le.mpr hi
  refine ⟨hle,?_⟩
  unfold Buffer
  rw [smul_smul,show 26*meshMargin N*a = (√N)⁻¹*(a*(104*log N)) by
    unfold meshMargin; ring]
  exact hg _ (hL'.trans_le hdiff)

#print axioms AnchoredWitness.grid
end
end KiwiLean.P5e.KOrder