import KiwiLean.R007.ExactUnequalCountDrift
import KiwiLean.R007.ExactPhysicalLateProbes
import KiwiLean.R007.ExactPairEarlyLate
/-! For all true cuts below the smaller side the unequal-side mean
correction is exactly the same random-free slope. There is no
approximation, and the same slope occurs in every low inequality too. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

def tailMean (q:Tilt)(L w:ℕ):ℝ:=∑j∈range w,geoMean (geomSuccess q (L+j))
def capMean (q:Tilt)(L w k:ℕ):ℝ:=∑j∈range w,(min k (L+j+1):ℕ)*geoMean (geomSuccess q (L+j))
def sideOffset(q:Tilt)(L w v:ℕ):ℝ:=SideCLT.sideCount q (L+w)-SideCLT.sideCount q (L+v)

theorem sideOffset_exact(q:Tilt)(L w v:ℕ):
    sideOffset q L w v=(w:ℝ)-(v:ℝ)+tailMean q L w-tailMean q L v:=by
  simp only [sideOffset,SideCLT.sideCount,sum_range_add,tailMean,Nat.cast_add];ring

theorem frozen_cap (q:Tilt)(L u r k:ℕ)(h:k≤L+u):
    capMean q L (u+r) k-(k:ℝ)*tailMean q L (u+r)=capMean q L u k-(k:ℝ)*tailMean q L u:=by
  unfold capMean tailMean
  rw [sum_range_add,sum_range_add]
  have E:(∑j∈range r,(min k (L+(u+j)+1):ℕ)*geoMean (geomSuccess q (L+(u+j))))=
      (k:ℝ)*∑j∈range r,geoMean (geomSuccess q (L+(u+j))):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;rw[min_eq_left (by omega)]
  rw[E];ring

theorem all_cap_mean_difference (q:Tilt)(L w v k:ℕ)(hw:k≤L+w)(hv:k≤L+v):
    capMean q L w k-capMean q L v k=(k:ℝ)*(tailMean q L w-tailMean q L v):=by
  rcases le_total w v with l|l
  · have H:=frozen_cap q L w (v-w) k hw;rw[Nat.add_sub_of_le l] at H;linarith
  · have H:=frozen_cap q L v (w-v) k hv;rw[Nat.add_sub_of_le l] at H;linarith

theorem uncentered_tail_read {w:ℕ}(q:Tilt)(L k:ℕ)(A:Fin w→ℕ):
    (tailCap L k A:ℝ)=cutRead L k (genuineWing q L A)+capMean q L w k ∧
    (tailCount A:ℝ)=(∑i,genuineWing q L A i)+tailMean q L w:=by
  rw [capMean,←Fin.sum_univ_eq_sum_range (fun j:ℕ=>(min k (L+j+1):ℕ)*geoMean (geomSuccess q (L+j))) w,
    tailMean,←Fin.sum_univ_eq_sum_range (fun j:ℕ=>geoMean (geomSuccess q (L+j))) w]
  constructor
  · unfold tailCap cutRead
    simp only [Nat.cast_sum,Nat.cast_mul]
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;unfold genuineWing centeredGeo;ring
  · unfold tailCount
    rw [Nat.cast_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;unfold genuineWing centeredGeo;ring

theorem exact_raw_centered_pair {w v:ℕ}(q:Tilt)(L k:ℕ)(hw:k≤L+w)(hv:k≤L+v)(A:Fin w→ℕ)(B:Fin v→ℕ):
    (tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v)=
        cutRead L k (genuineWing q L A)-cutRead L k (genuineWing q L B)+(k:ℝ)*sideOffset q L w v ∧
    (shift A B ((w:ℤ)-v):ℝ)=
        (∑i,genuineWing q L A i)-(∑i,genuineWing q L B i)+sideOffset q L w v:=by
  obtain ⟨AC,AN⟩:=uncentered_tail_read q L k A
  obtain ⟨BC,BN⟩:=uncentered_tail_read q L k B
  have E:=all_cap_mean_difference q L w v k hw hv
  rw[sideOffset_exact];constructor
  · rw[AC,BC];linarith only[E]
  · unfold shift;push_cast;rw[AN,BN];ring

#print axioms exact_raw_centered_pair
end KiwiLean.R007.BlockFourier.MacroBridge
