import KiwiLean.R007.OrdinaryEntranceMinPrice
import KiwiLean.R007.OrdinaryJointSignTransfer

/-! Uniform replacement of all the original early integer comparisons
by a fixed Borel test on two left sheets and finitely many uniform
pairs. The test is common to the weak and shifted comparisons and may
be intersected with an arbitrary event of the entire experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

def ordinaryEarlyComparison (K m : ℕ) (b : ℕ → ℝ) : Set (ArrayPair m) :=
  {v | ∀ k : ℕ, 0 < k → k ≤ K → b k ≤ rdgap k v}

def ordinaryEntranceMark (j : ℕ) {K : ℕ} (kp : 0 < K) : Set (EntranceMark j) :=
  {z | 0 ≤ entranceMin j kp z}

theorem ordinary_entrance_mark_meas (j : ℕ) {K : ℕ} (kp : 0 < K) :
    MeasurableSet (ordinaryEntranceMark j kp) :=
  measurableSet_le measurable_const (entrance_min_measurable j kp)

theorem ordinary_entrance_near {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M)
    (lim : (m : ℝ) ≤ M) {j : ℕ} (big : (2^j)^2 ≤ m)
    {K : ℕ} (b : ℕ → ℝ) (bound : ∀ k ≤ K, |b k| ≤ K)
    {δ : ℝ} (dp : 0 < δ)
    (small : ((1 + ∑ i : Fin j, (2:ℝ)^i.val) * K) / δ ≤ M)
    {k : ℕ} (hk : k ≤ K) (z : PermanentSample Ω m) :
    let X := rdgap k (permanentGibbsPair J hm mp lim z).swap / M
    |X - entrancePacketGap J hm mp lim j k z| ≤ δ →
      |X - b k / M - entranceRead j k (entranceData J big z)| ≤ 2*δ := by
  intro X near
  let G := ∑ i : Fin j, (2:ℝ)^i.val
  let Y := entrancePacketGap J hm mp lim j k z
  let Z := entranceRead j k (entranceData J big z)
  have bd : |b k / M| ≤ K / M := by
    rw [abs_div,abs_of_pos mp]
    exact div_le_div_of_nonneg_right (bound k hk) mp.le
  have rnd : |Y - Z| ≤ G * (K / M) :=
    (entrance_fixed_cap_price J hm mp lim big k z).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) mp.le) (by positivity))
  have fee : K / M + G * (K / M) ≤ δ := by
    rw [← mul_div_assoc,← add_div,← one_add_mul,div_le_iff₀ mp]
    exact ((div_le_iff₀ dp).mp small).trans_eq (mul_comm M δ)
  have H : X - b k / M - Z = ((X-Y) + (Y-Z)) - b k / M := by ring
  change |X-b k / M-Z| ≤ _
  rw [H]
  exact (abs_sub _ _).trans (((add_le_add ((abs_add_le _ _).trans (add_le_add near rnd)) bd)).trans
    (by linarith only [fee]))

theorem slope_integer_entrance_cap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {η : ℝ} (hp : 0 < η) (R : ℝ) :
    ∃ j : ℕ, 0 < j ∧ K ≤ 2^j ∧
    ∀ᶠ m : ℕ in atTop, (2^j)^2 ≤ m ∧
    ∀ (big : (2^j)^2 ≤ m) (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
      {T : ℝ} {ι : Type} [Countable ι] (t h : ι → ℝ),
      1 ≤ T → log ((m : ℝ)+1) ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ≤ K, |b k| ≤ K + R*sqrt M) →
      ∀ B : Set (PermanentSample Ω m),
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (B ∩ (F ⁻¹' ordinaryEarlyComparison K m b)) -
        Q.real (B ∩ (entranceData J big ⁻¹' ordinaryEntranceMark j kp))| ≤ η * P.real A := by
  obtain ⟨C,_,S⟩ := true_entrance_projection_price law
  let δ := η / 16
  have dp : 0 < δ := by unfold δ; positivity
  have decay : Tendsto (fun j : ℕ => C * K / δ * entranceTailQ^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      entranceTailQ_mem.1.le entranceTailQ_mem.2).const_mul (C * K / δ)
  obtain ⟨j,hj,price⟩ := ((eventually_ge_atTop K).and
    (decay.eventually (gt_mem_nhds (half_pos hp)))).exists
  have jp : 0 < j := kp.trans_le hj
  have kj : K ≤ 2^j := hj.trans (Nat.lt_two_pow_self (n:=j)).le
  refine ⟨j,jp,kj,?_⟩
  let D := ((1 + ∑ i : Fin j, (2:ℝ)^i.val) * K) / δ
  filter_upwards [eventually_ge_atTop ((2^j)^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop D,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((R/δ)^2)] with m big₀ small root
  refine ⟨big₀,?_⟩
  intro big hm M mp lim T ι _ t h time len times levels b bound B A Q F
  have shift : R ≤ δ * sqrt M := by
    have le := Real.sqrt_le_sqrt (root.trans lim)
    rw [Real.sqrt_sq_eq_abs] at le
    rw [mul_comm, ← div_le_iff₀ dp]
    exact (le_abs_self _).trans le
  let s := Finset.Icc 1 K
  have ne : s.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,kp⟩⟩
  let X := fun k z => rdgap k (F z) / M - b k / M
  let Y := fun k z => entranceRead j k (entranceData J big z)
  have cost : Q.real {z | ∃ k ∈ s, 4*δ < |X k z - Y k z|} ≤ P.real A * (C*K/δ) * entranceTailQ^j := by
    refine le_trans ?_ (S hm mp lim t h time len times levels K j kp kj dp)
    refine measureReal_mono ?_ (measure_ne_top Q _)
    rintro z ⟨k,ks,bad⟩
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp ks
    refine ⟨k,pos,le,lt_of_not_ge fun near => bad.not_ge ?_⟩
    have H := ordinary_entrance_near J hm mp lim big (fun _ => 0)
      (K:=K) (fun _ _ => by simp) dp (small.trans lim) le z near
    simp only [zero_div,sub_zero] at H
    have fee : (K:ℝ) ≤ δ * M := by
      have price := (div_le_iff₀ dp).mp (small.trans lim)
      rw [mul_comm δ]
      exact (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (le_add_of_nonneg_right (by positivity))).trans price
    have cap : |b k / M| ≤ 2*δ := by
      rw [abs_div,abs_of_pos mp,div_le_iff₀ mp]
      have r := mul_le_mul_of_nonneg_right shift (sqrt_nonneg M)
      rw [mul_assoc,Real.mul_self_sqrt mp.le] at r
      linarith only [fee,r,bound k le]
    unfold X Y
    rw [sub_right_comm]
    exact (abs_sub _ _).trans ((add_le_add H cap).trans_eq (by ring))
  have strip : Q.real {z | |s.inf' ne (fun k => Y k z)| ≤ 4*δ} ≤ (2*(4*δ))*P.real A := by
    cases j with
    | zero => omega
    | succ j => exact entrance_min_price J A big kp (by positivity)
  have left : F ⁻¹' ordinaryEarlyComparison K m b = {z | ∀ k ∈ s, 0 ≤ X k z} := by
    ext z
    simp only [ordinaryEarlyComparison,Set.mem_preimage,Set.mem_ofPred_eq,s,Finset.mem_Icc,
      X,sub_nonneg,div_le_div_iff_of_pos_right mp,and_imp]
    rfl
  have right : entranceData J big ⁻¹' ordinaryEntranceMark j kp = {z | ∀ k ∈ s, 0 ≤ Y k z} := by
    ext z
    change 0 ≤ s.inf' ne (fun k => Y k z) ↔ ∀ k ∈ s, 0 ≤ Y k z
    exact Finset.le_inf'_iff ne _
  rw [left,right]
  apply (price_simultaneous_sign_replacement Q s ne X Y B (by positivity) cost strip).trans
  have tail := mul_le_mul_of_nonneg_left price.le (measureReal_nonneg (μ:=P) (s:=A))
  dsimp only [δ] at tail ⊢
  linarith only [tail]

theorem ordinary_integer_entrance_cap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {η : ℝ} (hp : 0 < η) :
    ∃ j : ℕ, 0 < j ∧ K ≤ 2^j ∧
    ∀ᶠ m : ℕ in atTop, (2^j)^2 ≤ m ∧
    ∀ (big : (2^j)^2 ≤ m) (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
      {T : ℝ} {ι : Type} [Countable ι] (t h : ι → ℝ),
      1 ≤ T → log ((m : ℝ)+1) ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ≤ K, |b k| ≤ K) →
      ∀ B : Set (PermanentSample Ω m),
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (B ∩ (F ⁻¹' ordinaryEarlyComparison K m b)) -
        Q.real (B ∩ (entranceData J big ⁻¹' ordinaryEntranceMark j kp))| ≤ η * P.real A := by
  obtain ⟨j,jp,kj,H⟩ := slope_integer_entrance_cap law kp hp 0
  refine ⟨j,jp,kj,?_⟩
  filter_upwards [H] with m approx
  simpa only [zero_mul,add_zero] using approx

#print axioms slope_integer_entrance_cap
#print axioms ordinary_entrance_mark_meas
#print axioms ordinary_integer_entrance_cap
end KiwiLean.R007.Gaussian
