import KiwiLean.R007.PartitionSmoothness
import KiwiLean.R007.ParityInterpolate
import KiwiLean.R007.ConjugateCountStep
/-! Once the literal even-size conjugate-dominance equivalent is
established, there is no separate odd-size persistence theorem to
prove. The injection, partition-number smoothness and normalization
all use actual uniform ordinary partitions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Switch Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ENNReal
def good (n:ℕ):ℝ:=Nat.card {p:Nat.Partition n // pureConjugate p}
local instance (n:ℕ):MeasurableSpace (Nat.Partition n):=⊤
local instance (n:ℕ):DiscreteMeasurableSpace (Nat.Partition n):=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)
theorem good_eq_price (n:ℕ):(conjugateProbability n).toReal=good n/total n:=by
  classical
  let s:Set (Nat.Partition n):={p|pureConjugate p}
  have fin:s.Finite:=s.toFinite
  have cnt:Measure.count s=(Nat.card s:ℝ≥0∞):=by
    rw [Measure.count_apply_finite s fin,Nat.card_coe_set_eq,s.ncard_eq_toFinset_card fin]
  change (uniformOn (Set.univ:Set (Nat.Partition n)) s).toReal=_
  rw [uniformOn_univ,cnt,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  change (Nat.card s:ℝ)/(Fintype.card (Nat.Partition n):ℝ)=(Nat.card s:ℝ)/(Nat.card (Nat.Partition n):ℝ)
  rw [Nat.card_eq_fintype_card (α:=Nat.Partition n)]

theorem conjugate_even_to_all (a C:ℝ)
    (even:Tendsto (fun n:ℕ=>((2*n:ℕ):ℝ)^a*(conjugateProbability (2*n)).toReal) atTop (𝓝 C)):
    Tendsto (fun n:ℕ=>(n:ℝ)^a*(conjugateProbability n).toReal) atTop (𝓝 C):=by
  let g (n:ℕ):ℝ:=(n:ℝ)^a/total n
  have pos (n:ℕ) (h:0<n):0<g n:=div_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) (total_pos n)
  have mono (n:ℕ) (h:0<n):good n≤good (n+1):=by unfold good;exact_mod_cast conjugate_count_step n h
  have J: Tendsto (fun n=>g (n+1)/g n) atTop (𝓝 1):=by
    have K:=(power_ratio a).mul adjacent_count_ratio
    simp only [one_mul] at K
    apply K.congr';filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [g];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  have countform (n:ℕ):g n*good n=(n:ℝ)^a*(conjugateProbability n).toReal:=by
    rw [good_eq_price];dsimp [g];ring
  apply (interpolate_weighted g good pos mono J (even.congr (fun n=>(countform (2*n)).symm))).congr countform
#print axioms conjugate_even_to_all
end KiwiLean.R007.PartitionSmooth
