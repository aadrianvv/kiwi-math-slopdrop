import KiwiLean.R404.Dec24FisherGeometryWindows
import KiwiLean.R404.Dec24NolinOneWindow
/-! Ordinary Nolin 2008 (3.4), (6.1), (7.13), Remark 36 and genuine
critical one-arm (Kiwi R398) and four-arm (DGLZ) normalizations give all native FISHER
premises, including microscopic radii and both colours. The statement
is deliberately unfolded so the ordinary supplier does not import the
independent Fourier, topology, or terminal-difference proof. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
theorem published_uniform_fisher {ε q g η Λ c d:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ (t₀:ℕ)(K k cShield c₀ c₁ c₂ c₃ δ:ℝ),
    20≤t₀ ∧ 0≤K ∧ 0<k ∧ 0<cShield ∧ 0<δ ∧ 0<c₀ ∧ c₀≤1 ∧ 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧
    ∀ p:ℝ→Bias, SmallBias Λ p →
    ∀ᶠ R in atTop, δ≤((p R):ℝ) ∧ δ≤1-(p R:ℝ) ∧
      ∀ s:ℕ, 0<s → ((4*s:ℕ):ℝ)≤R → FisherPublishedInputs s t₀ (p R) K k cShield c₀ c₁ c₂ c₃ := by
  obtain ⟨k,K,kp,Kp,arms⟩:=common_colored_powers (A:=1) P amp oneWord one_pos lp dp sharp4 sharp1
  obtain ⟨w,wp,windows⟩:=common_strip_windows P lp sharp4
  let J:=max 100 ⌈100/w⌉₊
  let a:=q^(2*J+1)
  have ap:0<a:=pow_pos P.positive_q _
  have jl:100≤J:=le_max_left _ _
  have jw:100≤(J:ℝ)*w := (div_le_iff₀ wp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨80,K,k,a^4,min a 1,a^4,a^4,a,1/4,by norm_num,Kp.le,kp,pow_pos ap _,by norm_num,
    lt_min ap one_pos,min_le_right _ _,pow_pos ap _,pow_pos ap _,ap,?_⟩
  intro p h
  filter_upwards [arms p h,windows p h,smallBias_near h (by norm_num:0<(1/4:ℝ)),eventually_ge_atTop (2/w)] with R ar wnd bi big
  obtain ⟨m1,op,sh⟩:=wnd
  obtain ⟨lo,hi⟩:=abs_lt.mp bi
  refine ⟨by linarith,by linarith,?_⟩
  intro s hs sR
  have range:22*s≤J*⌊w*R⌋₊:=by
    have wr:2≤w*R:=by have z:=(div_le_iff₀ wp).mp big;linarith only [z]
    have rp:0<R:=(div_pos (by norm_num) wp).trans_le big
    have mid:w*R/2≤(⌊w*R⌋₊:ℝ):=by have z:=Nat.lt_floor_add_one (w*R);linarith only [z,wr]
    have jR:=mul_le_mul_of_nonneg_right jw rp.le
    have jmid:=mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg J)
    push_cast at sR
    exact_mod_cast (show 22*(s:ℝ)≤(J:ℝ)*(⌊w*R⌋₊:ℝ) by nlinarith only [sR,jR,jmid])
  exact fisher_from_two_strips op sh m1 jl range hs (fun n hn hi=>ar n hn (by
    rw [one_mul];exact (Nat.cast_le.mpr hi).trans sR))
#print axioms published_uniform_fisher
end KiwiLean.R404.Triangular.OrdinaryArms
