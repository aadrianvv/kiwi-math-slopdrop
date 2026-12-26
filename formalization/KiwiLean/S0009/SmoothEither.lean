import KiwiLean.S0009.TraceEstimate
import KiwiLean.S0009.Correlation

/-! A bad event determined by either side of an intermediate
passage leaves one independent duration to smooth. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma smooth_either {a b : ℕ} {u : ℝ} (l : V.Smooth a u) (r : V.Smooth b u) {W : Set Word}
    {n : ℕ} (d : W ⊆ duration n) {A B : Set Word}
    (h : ∀ v ∈ pass a, ∀ w ∈ pass b, v++w ∈ W → v ∈ A ∨ w ∈ B) :
    (V.through (a+b)).real W ≤ u*(V.through a).real A + u*(V.through b).real B := by
  let T := join (pass a ∩ A) univ
  have E : W ⊆ W ∩ T ∪ W \ T :=
    fun w hw => (Classical.em (w ∈ T)).imp (fun e => ⟨hw,e⟩) (fun e => ⟨hw,e⟩)
  apply (measureReal_mono E).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · apply V.smooth_right r (inter_subset_left.trans d)
    rintro v hv w _ ⟨_,u,hu,t,_,e⟩
    exact (pass_stop _).unique hu.1 hv e ▸ hu.2
  apply V.smooth_left l (sdiff_subset.trans d)
  rintro v hv w hw ⟨g,f⟩
  exact (h v hv w hw g).resolve_left fun e => f ⟨v,⟨hv,e⟩,w,mem_univ _,rfl⟩

def Descends (b : ℕ) := join (pass (-↑b)) univ

lemma descent_price (c b : ℕ) :
    (V.through c).real (Descends b) ≤ exp (-(b*V.speed)) := by
  have H : V.drift.law (Descends b ∩ pass c) ≤ V.drift.law (pass (-↑b)) := by
    refine V.drift.stop_prefix (pass_stop _) ((pass_stop _).subset inter_subset_right) ?_
    rintro w ⟨⟨u,hu,v,_,rfl⟩,_⟩
    exact ⟨u,hu,v,rfl⟩
  rw [through,measureReal_def,Measure.restrict_apply (word_meas _)]
  apply (ENNReal.toReal_mono (V.drift.finite (pass_stop _)) H).trans
  change V.drift.law.real _ ≤ _
  rw [V.drift_pass_neg,mul_comm (2:ℕ),pow_mul]
  have F := V.corr_small b
  simp only [corr,Int.natAbs_natCast,dist] at F
  apply (pow_le_pow_left₀ (pow_pos V.rp b).le F 2).trans
  rw [←Real.exp_nat_mul,exp_le_exp]
  push_cast
  linarith

end Tilt
end KiwiLean.S0009
