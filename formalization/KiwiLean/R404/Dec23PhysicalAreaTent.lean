import KiwiLean.R404.Dec23AnchoredAreaTemplate
import KiwiLean.R404.Dec23CamiaProbeGeometry
import KiwiLean.R404.Dec23HeavyRimEscape
/-! Genuine finite-volume tests used by the fixed signed ordinary data:
the physical exponent, the cutoff and Lipschitz price have their original
units. The supercritical infinite cluster has exactly zero weight. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory HeavyRim
open scoped ENNReal Topology Classical

def physicalAreaTent (c v x:ℝ):ℝ:=volumeTent ((c*x-1)/v)

theorem physicalAreaTent_cont (c v:ℝ):Continuous (physicalAreaTent c v):=
  volumeTent_cont.comp (((continuous_id.const_mul c).sub continuous_const).div_const v)

theorem physicalAreaTent_zero (c:ℝ){v:ℝ}(vp:0<v):physicalAreaTent c v 0=0:=by
  apply volumeTent_zero
  left
  exact div_nonpos_of_nonpos_of_nonneg (by simp) vp.le

theorem physicalAreaTent_unit (c v x:ℝ):0≤physicalAreaTent c v x ∧ physicalAreaTent c v x≤1:=
  ⟨volumeTent_nonneg _,volumeTent_le_one _⟩

theorem physicalAreaTent_lip {c v:ℝ}(cp:0<c)(vp:0<v)(x y:ℝ):
    |physicalAreaTent c v x-physicalAreaTent c v y|≤(c/v)*|x-y|:=by
  apply (volumeTent_lipschitz _ _).trans
  rw [←sub_div,show (c*x-1)-(c*y-1)=c*(x-y) by ring,abs_div,abs_mul,abs_of_pos cp,abs_of_pos vp]
  exact le_of_eq (by ring)

theorem physicalAreaTent_cut {c v R:ℝ}(cp:0<c)(vp:0<v)(rp:0<R){m:ℕ}
    (cut:((1+2*v)/c)*R^volumeExponent≤(m:ℝ)):
    ∀j:ℕ,m≤j→ physicalAreaTent c v (R^(-volumeExponent)*(j:ℝ))=0:=by
  intro j hj
  apply volumeTent_zero
  apply Or.inr
  apply (le_div_iff₀ vp).mpr
  have P:0<R^volumeExponent:=Real.rpow_pos_of_pos rp _
  have top:(1+2*v)/c≤(j:ℝ)/R^volumeExponent:=(le_div_iff₀ P).mpr (cut.trans (by exact_mod_cast hj))
  have ok:1+2*v≤c*((j:ℝ)/R^volumeExponent):=by
    simpa only [mul_comm _ c] using (div_le_iff₀ cp).mp top
  rw [Real.rpow_neg rp.le,←div_eq_inv_mul]
  linarith only [ok]

theorem physical_tent_is_reference (c:ℝ){v:ℝ}(vp:0<v){m:ℕ}(mp:0<m)(w:Config):
    fullStatistic (fun j=> physicalAreaTent c v ((volumeRadius m)^(-volumeExponent)*(j:ℝ))) w=
      referenceAreaTemplate m c v w:=by
  rw [fullStatistic,Real.rpow_neg (volumeRadius_pos mp).le,volRadius_power_volume mp]
  by_cases fin:(originCluster w).Finite
  · rw [ite_eq_left fin]
    change volumeTent ((c*((m:ℝ)⁻¹*((originCluster w).ncard:ℝ))-1)/v)=
        volumeTent ((c*((originCluster w).ncard:ℝ)/(m:ℝ)-1)/v)
    ring_nf
  · rw [ite_eq_right fin]
    have none:(originCluster w).encard=⊤:=Set.encard_eq_top_iff.mpr fin
    simp only [referenceAreaTemplate,clusterVolume,none,ENat.toNat_top,Nat.cast_zero,mul_zero,zero_div]
    exact (volumeTent_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (by norm_num) vp.le))).symm

#print axioms physicalAreaTent_cut
#print axioms physical_tent_is_reference
end KiwiLean.R404.Triangular.RecordCross
end
