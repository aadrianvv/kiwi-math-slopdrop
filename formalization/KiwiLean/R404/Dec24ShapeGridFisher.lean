import KiwiLean.R404.Dec24PublishedFisher
import KiwiLean.R404.Dec24UniformBiasExtraction
/-! Raw-bias compactness of the literal FISHER supplier at every integer
base r=4s, including its nondegenerate bias interval. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology
theorem eventually_four {P:ℝ→Prop}(h:∀ᶠ R:ℝ in atTop,P R):∀ᶠ s:ℕ in atTop,P ((4*s:ℕ):ℝ):=by
  obtain ⟨U,hu⟩:=eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop ⌈U⌉₊] with s l
  exact hu _ ((Nat.le_ceil U).trans (Nat.cast_le.mpr (l.trans (by omega))))
theorem published_four_grid {ε q g h Λ c d:ℝ} (P:PublishedStrips ε q g h)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)):
    ∃ (t₀:ℕ)(K k cShield c₀ c₁ c₂ c₃ δ:ℝ),
    20≤t₀ ∧ 0≤K ∧ 0<k ∧ 0<cShield ∧ 0<δ ∧ 0<c₀ ∧ c₀≤1 ∧ 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧
    ∀ᶠ s:ℕ in atTop,∀p:Bias, |(p:ℝ)-1/2| * ((4*s:ℕ):ℝ)^(3/4:ℝ)≤Λ →
      δ≤(p:ℝ) ∧ δ≤1-(p:ℝ) ∧ FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃:=by
  obtain ⟨t,K,k,shield,q₀,a,b,c₃,e,ti,Kp,kp,sh,ep,Q,Q1,ap,bp,cp,all⟩:=
    published_uniform_fisher P amp oneWord lp dp sharp4 sharp1
  let Cond:=fun (R:ℝ)(p:Bias)=>|(p:ℝ)-1/2|≤Λ*R^(-(3/4:ℝ))
  have base:∀ᶠ u:ℝ in atTop,Cond u KiwiLean.R398.Arm.critical:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    change |(1/2:ℝ)-1/2|≤Λ*u^(-(3/4:ℝ));rw [sub_self,abs_zero]
    exact mul_nonneg lp.le (Real.rpow_nonneg up.le _)
  let Test:=fun (u:ℝ)(p:Bias)=>e≤(p:ℝ) ∧ e≤1-(p:ℝ) ∧ ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤u→
    FisherPublishedInputs s t p K k shield q₀ a b c₃
  have data:∀ᶠ u:ℝ in atTop,∀p:Bias,Cond u p→Test u p:=
    diagonal_uniform KiwiLean.R398.Arm.critical base (fun f good=>all f good)
  refine ⟨t,K,k,shield,q₀,a,b,c₃,e,ti,Kp,kp,sh,ep,Q,Q1,ap,bp,cp,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_four data] with s sp Q p band
  have rp:(0:ℝ)<(4*s:ℕ):=by exact_mod_cast (show 0<4*s by omega)
  have cond:Cond ((4*s:ℕ):ℝ) p:=by
    have I:=(le_div_iff₀ (Real.rpow_pos_of_pos rp (3/4:ℝ))).mpr band
    simpa only [Cond,Real.rpow_neg rp.le,div_eq_mul_inv] using I
  obtain ⟨bl,br,data⟩:=Q p cond
  exact ⟨bl,br,data s sp le_rfl⟩
#print axioms published_four_grid
end KiwiLean.R404.Triangular.Shape
