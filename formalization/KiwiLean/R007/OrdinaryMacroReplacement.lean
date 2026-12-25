import KiwiLean.R007.OrdinaryMacroPermanentCoupling
/-! For every fixed accuracy in physical macroscopic units, the price of
a failed replacement is little-o of the actual retained probability,
uniformly in every height, original temperature and finite Durfee side.
Both true moderate geometric windows and the last cut are included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

theorem permanent_macro_replacement {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {δ ε:ℝ}(dp:0<δ)(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M){ι:Type}[Countable ι]
    {T:ℝ}(t h:ι→ℝ)(_T1:1≤T)(_length:log ((m:ℝ)+1)≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i),
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z|∃k:ℕ,δ*sqrt ((m:ℝ)+1)<
       abs (lowGap M (permanentGibbsPair J hm mp lim z) k-permanentThermalRead J M k z)}≤P.real A*ε:=by
  obtain ⟨C,c0,S⟩:=permanent_true_macro_price J law 48 le_rfl
  have E:=(macro_relative_rate 48 (by norm_num) C 1 zero_le_one).eventually (gt_mem_nhds ep)
  have D:=macro_ceiling_disappears.eventually (gt_mem_nhds dp)
  filter_upwards [E,D] with m small close
  intro hm M mp lim ι _ T t h T1 length times levels A Q
  have pm:0<(m:ℝ):=by exact_mod_cast hm
  have root:=sqrt_pos.mpr pm
  have cm:0<macroCeiling m:=rpow_pos_of_pos pm _
  have bound:=S hm mp lim t h T1 length times levels cm
  have down:2*((Nat.log 2 m:ℝ)+1)*macroCeiling m≤δ*sqrt ((m:ℝ)+1):=by
    exact ((div_lt_iff₀ root).mp close).le.trans
       (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) dp.le)
  have sub : {z | ∃ k : ℕ, δ*sqrt ((m:ℝ)+1) <
      abs (lowGap M (permanentGibbsPair J hm mp lim z) k-permanentThermalRead J M k z)} ⊆
      {z | ∃ k : ℕ, 2*((Nat.log 2 m:ℝ)+1)*macroCeiling m <
      abs (lowGap M (permanentGibbsPair J hm mp lim z) k-permanentThermalRead J M k z)} := by
    rintro z ⟨k,bad⟩
    exact ⟨k,down.trans_lt bad⟩
  exact (measureReal_mono sub (measure_ne_top Q _)).trans
    (bound.trans (mul_le_mul_of_nonneg_left small.le measureReal_nonneg))

#print axioms permanent_macro_replacement
end KiwiLean.R007.BlockApprox
