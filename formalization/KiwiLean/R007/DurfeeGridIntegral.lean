import KiwiLean.R007.SideGaussianTails
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Intervals
/-! An exact bridge between the discrete side weights and a real
step density; the Durfee mode is counted exactly once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open Set MeasureTheory Finset
open scoped ENNReal

def gridCell (s:ℝ) (j:ℕ):Set ℝ:=Ico ((j:ℝ)/s) (((j:ℝ)+1)/s)

theorem mem_grid {s:ℝ} (p:0<s) (x:ℝ) (j:ℕ):
    x∈gridCell s j ↔ 0≤x ∧ ⌊x*s⌋₊=j := by
  change (j:ℝ)/s≤x ∧ x<((j:ℝ)+1)/s ↔ _
  constructor
  · intro h
    have H:=le_trans (div_nonneg (Nat.cast_nonneg _) p.le) h.1
    refine ⟨H,(Nat.floor_eq_iff (mul_nonneg H p.le)).mpr ⟨(div_le_iff₀ p).mp h.1,(lt_div_iff₀ p).mp h.2⟩⟩
  · rintro ⟨h,J⟩
    obtain ⟨l,r⟩:=(Nat.floor_eq_iff (mul_nonneg h p.le)).mp J
    exact ⟨(div_le_iff₀ p).mpr l,(lt_div_iff₀ p).mpr r⟩

theorem grid_partition {s:ℝ} (p:0<s):
    (⋃j:ℕ,gridCell s j)=Set.Ici 0 ∧ Pairwise (fun i j:ℕ=>Disjoint (gridCell s i) (gridCell s j)) := by
  constructor
  · ext x
    constructor
    · intro h;obtain ⟨j,H⟩:=mem_iUnion.mp h;exact ((mem_grid p x j).mp H).1
    · intro h;exact mem_iUnion.mpr ⟨⌊x*s⌋₊,(mem_grid p x _).mpr ⟨h,rfl⟩⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro x h g
    exact ij (((mem_grid p x i).mp h).2.symm.trans ((mem_grid p x j).mp g).2)

theorem exact_grid_integral {s:ℝ} (p:0<s) (f:ℕ→ℝ)
    (I:IntegrableOn (fun x:ℝ=>f ⌊x*s⌋₊) (Set.Ici 0)):
    (∫x in Set.Ici (0:ℝ),f ⌊x*s⌋₊)=(∑'i:ℕ,f i)/s := by
  obtain ⟨U,D⟩:=grid_partition p
  let g:=fun x:ℝ=>f ⌊x*s⌋₊
  have E(j:ℕ):(∫x in gridCell s j,g x)=f j/s:=by
    calc _=∫_x in gridCell s j,f j:=by
           apply setIntegral_congr_fun measurableSet_Ico
           intro x hx;change f ⌊x*s⌋₊=f j;rw [((mem_grid p x j).mp hx).2]
         _=f j/s:=by
           rw [setIntegral_const,gridCell,Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith : (j:ℝ)≤j+1) p.le),smul_eq_mul]
           ring
  change (∫x in Set.Ici (0:ℝ),g x)=_
  have M (i:ℕ):MeasurableSet (gridCell s i):=measurableSet_Ico
  have K:IntegrableOn g (⋃j:ℕ,gridCell s j):=by rw [U];exact I
  rw [←U,integral_iUnion M D K]
  simp_rw [E];exact tsum_div_const

theorem mode_split_sum (q:Tilt) :
    let m:=sideMode q
    (∑'j:ℕ,sideWeight q (m+j)/sideWeight q m)+
    (∑'j:ℕ,if j<m then sideWeight q (m-(j+1))/sideWeight q m else 0)
      =normalizer q/sideWeight q m := by
  intro m
  let w:=fun j=>sideWeight q j/sideWeight q m
  have fin:(∑'j:ℕ,if j<m then w (m-(j+1)) else 0)=∑ j∈range m,w j:=by
    rw [tsum_eq_sum (s:=range m) (fun j hj=>ite_eq_right (by simpa only [Finset.mem_range] using hj))]
    calc _=∑j∈range m,w (m-1-j):=by
           apply sum_congr rfl;intro j hj
           rw [ite_eq_left (Finset.mem_range.mp hj),show m-(j+1)=m-1-j by omega]
         _=_:=Finset.sum_range_reflect w m
  change (∑'j:ℕ,w (m+j))+(∑'j:ℕ,if j<m then w (m-(j+1)) else 0)=_
  rw [fin,add_comm]
  have S:=((sideWeight_summable q).div_const (sideWeight q m)).sum_add_tsum_nat_add m
  calc _=∑'j:ℕ,w j:=by simpa only [Nat.add_comm m] using S
       _=_:=tsum_div_const

#print axioms exact_grid_integral
#print axioms mode_split_sum
end KiwiLean.R007.SideCLT
