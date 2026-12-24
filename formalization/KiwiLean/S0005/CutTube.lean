import KiwiLean.S0005.CutSigns

/-! S0005. Positive mass of every tube around a straight line. With
short enough steps one can steer toward the line by prescribing only
the signs and bounded size of the next standardized displacement. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

private theorem along {x s t u v a b δ r K : ℝ} (hd : 0 < δ)
    (hs : |x*δ^2| ≤ δ) (hk : (K+4)*δ ≤ r) (ht : t ∈ Icc s (s+δ^2))
    (ha : |a-x*s| ≤ 3*δ) (hb : |b| ≤ K) (he : u-a = δ*b)
    (hv : v = x*t) : |u-v| ≤ r := by
  have H : |x*(t-s)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [abs_mul,abs_of_nonneg (sq_nonneg δ)] at hs
    exact (mul_le_mul_of_nonneg_left (show t-s ≤ δ^2 by linarith [ht.2])
      (abs_nonneg _)).trans hs
  rw [abs_le] at ha hb H ⊢
  constructor <;> nlinarith

private def closeTo (p : Curve) (x y r δ t : ℝ) :=
  (|(p t).re - x*t| ≤ 3*δ ∧ |(p t).im - y*t| ≤ 3*δ) ∧
  ∀ s ∈ Icc (0:ℝ) t, |(p s).re - x*s| ≤ r ∧ |(p s).im - y*s| ≤ r

variable {x y r δ K : ℝ}

private theorem next_close {s : ℝ} (hd : 0 < δ) (hx : |x*δ^2| ≤ δ) (hy : |y*δ^2| ≤ δ)
    (hk : (K+4)*δ ≤ r) {ω : Ω} {c : Bool × Bool}
    (hw : ContinuousOn (fun t => W t ω) (Icc (0:ℝ) 1)) (h0 : 0 ≤ s) (h1 : s+δ^2 ≤ 1)
    (old : closeTo (fun t => W t ω) x y r δ s)
    (hc : (W s ω).re - x*s ∈ correction c.1 ∧ (W s ω).im - y*s ∈ correction c.2)
    (hg : ω ∈ occurs W s (s+δ^2) (signTest c ∩ tube 0 0 K)) :
    closeTo (fun t => W t ω) x y r δ (s+δ^2) := by
  have hs : s < s+δ^2 := by nlinarith
  let p := history (segment W s (s+δ^2)) 1 ω
  have hE {t : ℝ} (ht : t ∈ Icc s (s+δ^2)) :
      W t ω - W s ω = (δ:ℂ)*p ((t-s)/δ^2) := by
    simpa only [add_sub_cancel_left,Real.sqrt_sq hd.le] using seg_value W ω hs ht
  have hh : W (s+δ^2) ω - W s ω = (δ:ℂ)*p 1 := by
    simpa only [add_sub_cancel_left,Real.sqrt_sq hd.le] using seg_end W ω hs
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hr hi
  constructor
  · have c₁ := correction_bound hd.le old.1.1 hc.1 hg.1.1 hx
    have c₂ := correction_bound hd.le old.1.2 hc.2 hg.1.2 hy
    change |(W s ω).re - x*s + δ*(p 1).re - x*δ^2| ≤ 3*δ at c₁
    change |(W s ω).im - y*s + δ*(p 1).im - y*δ^2| ≤ 3*δ at c₂
    dsimp only
    rw [←hr] at c₁
    rw [←hi] at c₂
    constructor
    · convert c₁ using 2; ring
    · convert c₂ using 2; ring
  intro t ht
  rcases le_total t s with hts|hst
  · exact old.2 t ⟨ht.1,hts⟩
  have hu : (t-s)/δ^2 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hst) (sq_nonneg _),
      (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
  have H := tube_criterion (seg_cont hw h0 hs.le h1) hg.2 hu
  simp only [zero_mul,sub_zero] at H
  have E := hE ⟨hst,ht.2⟩
  constructor
  · exact along hd hx hk ⟨hst,ht.2⟩ old.1.1 H.1 (by simpa using congrArg Complex.re E) rfl
  · exact along hd hy hk ⟨hst,ht.2⟩ old.1.2 H.2 (by simpa using congrArg Complex.im E) rfl

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem walk (h : Brownian μ W) (hd : 0 < δ) (hx : |x*δ^2| ≤ δ)
    (hy : |y*δ^2| ≤ δ) (hk : (K+4)*δ ≤ r) (hr : 0 < r)
    (P : ∀ b : Bool × Bool, 0 < mass μ W (signTest b ∩ tube 0 0 K))
    (i : ℕ) (hi : i*δ^2 ≤ (1:ℝ)) :
    ∃ A : Set Ω, MeasurableSet[window W 0 (i*δ^2)] A ∧ 0 < μ A ∧
      ∀ ω ∈ A, ContinuousOn (fun t => W t ω) (Icc (0:ℝ) 1) → W 0 ω = 0 →
        closeTo (fun t => W t ω) x y r δ (i*δ^2) := by
  induction i with
  | zero =>
    exact ⟨univ,MeasurableSet.univ,by simp,fun ω _ _ hw => by simp [closeTo,hw,hd.le,hr.le]⟩
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hi ⊢
    let s := i*δ^2
    have h0 : 0 ≤ s := by unfold s; positivity
    have h1 : s < s+δ^2 := by nlinarith
    obtain ⟨A,mA,pA,kA⟩ := ih (h1.le.trans hi)
    obtain ⟨b,B,mB,pB,gB,fB⟩ := select_signs h0 x y mA pA
    let C := occurs W s (s+δ^2) (signTest b ∩ tube 0 0 K)
    have m := (signTest_meas b).inter (tube_meas 0 0 K)
    have mC : MeasurableSet[window W s (s+δ^2)] C := occurs_meas h1.le m
    have pC : 0 < μ C := pos_real.mp (by rw [show C = _ from rfl,occurs_mass h h0 h1 hi m]; exact P _)
    have I := (win_indep h le_rfl le_rfl h0 h1 hi).indepSet_of_measurableSet mB mC
    refine ⟨B ∩ C, (win_mono W (Icc_subset_Icc le_rfl h1.le) _ mB).inter
      (win_mono W (Icc_subset_Icc h0 le_rfl) _ mC),?_,?_⟩
    · rw [I.measure_inter_eq_mul]
      exact ENNReal.mul_pos pB.ne' pC.ne'
    rintro ω ⟨hb,hc⟩ hw hz
    exact next_close hd hx hy hk hw h0 hi (kA ω (gB hb) hw hz)
      (by simpa only [hz,sub_zero] using fB ω hb) hc

theorem tube_pos (h : Brownian μ W) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < mass μ W (tube x y r) := by
  obtain ⟨K,hK,P⟩ := signs h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max |x| |y|) ((K+4)/r))
  obtain ⟨hxy,hk⟩ := max_lt_iff.mp hn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hk
  let δ := (n:ℝ)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have he : ((n^2:ℕ):ℝ)*δ^2 = 1 := by unfold δ; push_cast; field_simp
  have hx (z : ℝ) (hz : |z| < n) : |z*δ^2| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg δ),sq,←mul_assoc]
    apply mul_le_of_le_one_left hd.le
    unfold δ
    rw [←div_eq_mul_inv]
    exact (div_le_one hn').mpr hz.le
  have hc : (K+4)*δ ≤ r := by
    unfold δ
    rw [←div_eq_mul_inv,div_le_iff₀ hn']
    exact (div_lt_iff₀ hr).mp hk |>.le.trans_eq (mul_comm ..)
  obtain ⟨A,_,pA,kA⟩ := walk h hd (hx x (max_lt_iff.mp hxy).1)
    (hx y (max_lt_iff.mp hxy).2) hc hr P (n^2) he.le
  rw [he] at kA
  rw [mass,pos_real]
  refine pA.trans_le (measure_mono_ae ?_)
  filter_upwards [h.continuous,h.start] with ω hw hz hω
  intro j
  have hj := Ico_subset_Icc_self (grid j).2
  rw [history_eval hj]
  exact (kA ω hω hw hz).2 _ hj

#print axioms tube_pos
end KiwiLean.S0005.Cut
