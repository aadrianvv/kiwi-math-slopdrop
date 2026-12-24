import KiwiLean.R404.Dec24UniformBiasExtraction
import KiwiLean.R404.Dec24NolinOneWindow
/-! Simultaneous all-bias coloured strip and one-arm laws for the positive
canonical record. All constants, including the integer cutoff, precede every
bias, center, and observation radius. This is stronger than pathwise eventuality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology

theorem canonical_uniform_windows {ε q g η c d:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ (lmin J:ℕ)(w b K:ℝ),20≤lmin ∧ 100≤J ∧ 0<w ∧ 0<b ∧ 0<K ∧ q≤1 ∧
      ∀ l:ℕ,lmin≤l→∀ p:Bias, |(p:ℝ)-1/2| *(l:ℝ)^(3/4:ℝ)≤1 →
        (1/4:ℝ)≤p ∧ (1/4:ℝ)≤1-(p:ℝ) ∧ 1≤⌊w*l⌋₊ ∧ 22*l≤J*⌊w*l⌋₊ ∧
        StripWindow p q ⌊w*l⌋₊ ∧ StripWindow (unitInterval.symm p) q ⌊w*l⌋₊ ∧
        ∀ (y:Site)(n:ℕ),0<n→n≤3*l→ b*(n:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm y n) ∧
          (siteLaw p).real (fullPlaneArm y n) ≤ K*(n:ℝ)^(-armExponent) := by
  obtain ⟨b,K,bp,Kp,arms⟩:=common_colored_powers (A:=3) P amp oneWord (by norm_num) one_pos dp sharp4 sharp1
  obtain ⟨w,wp,windows⟩:=common_strip_windows P one_pos sharp4
  let J:=max 100 ⌈100/w⌉₊
  have jl:100≤J:=le_max_left _ _
  have jw:100≤(J:ℝ)*w := (div_le_iff₀ wp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  let Test:=fun (R:ℝ)(p:Bias)=> (1/4:ℝ)≤p ∧ (1/4:ℝ)≤1-(p:ℝ) ∧ 1≤⌊w*R⌋₊ ∧
        22*R≤(J:ℝ)*(⌊w*R⌋₊:ℝ) ∧ StripWindow p q ⌊w*R⌋₊ ∧ StripWindow (unitInterval.symm p) q ⌊w*R⌋₊ ∧
        ∀ n:ℕ,0<n → (n:ℝ)≤3*R → BoxPowers p b K n
  have good (p:ℝ→Bias)(h:SmallBias 1 p):∀ᶠ R:ℝ in atTop,Test R (p R):=by
    filter_upwards [arms p h,windows p h,smallBias_near h (by norm_num:0<(1/4:ℝ)),eventually_ge_atTop (2/w)] with R ar wnd bi big
    obtain ⟨m1,op,sh⟩:=wnd
    obtain ⟨lo,hi⟩:=abs_lt.mp bi
    have wr:2≤w*R:=by have z:=(div_le_iff₀ wp).mp big;linarith only [z]
    have rp:0<R:=(div_pos (by norm_num) wp).trans_le big
    have mid:w*R/2≤(⌊w*R⌋₊:ℝ):=by have z:=Nat.lt_floor_add_one (w*R);linarith only [z,wr]
    have jR:=mul_le_mul_of_nonneg_right jw rp.le
    have jmid:=mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg J)
    exact ⟨by linarith only [lo],by linarith only [hi],m1,by nlinarith only [jR,jmid,rp],op,sh,ar⟩
  obtain ⟨l₀,_,each⟩:=unit_bias_uniform (Test:=Test) good
  have qbound:q≤1:=by
    let l:=max 20 l₀
    have pc: |(KiwiLean.R398.Arm.critical:ℝ)-1/2| *(l:ℝ)^(3/4:ℝ)≤1:=by change |(1/2:ℝ)-1/2| *(l:ℝ)^(3/4:ℝ)≤1;norm_num
    obtain ⟨_,_,m,_,W,_⟩:=each l (le_max_right _ _) _ pc
    exact (W.lower 1 (by decide) m).trans measureReal_le_one
  refine ⟨max 20 l₀,J,w,b,K,le_max_left _ _,jl,wp,bp,Kp,qbound,?_⟩
  intro l hl p hp
  obtain ⟨near,dual,m1,m22,op,shut,ar⟩:=each l ((le_max_right _ _).trans hl) p hp
  refine ⟨near,dual,m1,by exact_mod_cast m22,op,shut,?_⟩
  intro y n hn hi
  rw [fullPlaneArm_measureReal_eq_origin]
  exact ar n hn (by exact_mod_cast hi)
#print axioms canonical_uniform_windows
end KiwiLean.R404.Triangular.OrdinaryArms
