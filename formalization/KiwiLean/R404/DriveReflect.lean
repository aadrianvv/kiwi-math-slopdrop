import KiwiLean.R404.DriveReference

/-! A deterministic lower barrier for the comparison process.
The allowed oscillation in the driver's lower increment bound
passes directly to the lower angular barrier. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace Reference
variable {d T ρ : ℝ} {a f : ℝ → ℝ} (h : Reference d T a f)

include h in
theorem lower (dp : 0 < d) (ds : d ≤ 1/4) (rp : 0 ≤ ρ)
    (ca : ContinuousOn a (Icc 0 T)) (zero : a 0 = 0)
    (modulus : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → a s - a t ≤ ρ + (t-s)/d)
    {t : ℝ} (ht : t ∈ Icc 0 T) : -ρ ≤ a t + f t := by
  by_cases ok : 0 ≤ a t + f t
  · exact (neg_nonpos.mpr rp).trans ok
  let S := Icc 0 t ∩ (fun u => a u + f u) ⁻¹' Ici 0
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have cl : IsClosed S :=
    ((ca.add h.continuous).mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have mem : (0:ℝ) ∈ S := ⟨⟨le_rfl,ht.1⟩,show 0 ≤ a 0+f 0 by rw [zero,h.1,add_zero]⟩
  obtain ⟨s,hs,last⟩ := (isCompact_Icc.of_isClosed_subset cl inter_subset_left).exists_isMaxOn
    ⟨0,mem⟩ continuousOn_id
  have start : 0 ≤ a s + f s := hs.2
  have st : s < t := hs.1.2.lt_of_ne (by rintro rfl;exact ok start)
  obtain ⟨c,hc,e⟩ := h.secant hs.1.1 st ht.2
  have fail : a c + f c < 0 := by
    refine lt_of_not_ge fun pos => hc.1.not_ge ?_
    exact last (show c ∈ S from ⟨⟨hs.1.1.trans hc.1.le,hc.2.le⟩,pos⟩)
  have cut : confine d (a c + f c) = d :=
    max_eq_right ((min_le_left _ _).trans (fail.le.trans dp.le))
  rw [angular,cut] at e
  have rate := (div_le_iff₀ dp).mpr (cot_mid dp ds)
  have gain := mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr st.le)
  rw [one_div,inv_mul_eq_div] at gain
  linarith only [e,gain,start,modulus s t hs.1.1 st.le ht.2]

end Reference
#print axioms Reference.lower

end
end KiwiLean.R404.Triangular.Drive
