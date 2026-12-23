import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
/-! An actual continuous compact axial tent for the triangular lattice.
The finite sum has an explicit leading area, without a smooth-domain
lattice point estimate or an unidentified normalization constant. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm

def box (m:ℕ) : Finset Site := (finite_boxAround 0 m).toFinset

@[simp] theorem mem_box {x:Site} {m:ℕ} : x∈box m ↔ siteRadius x ≤ m := by
  simp only [box,Set.Finite.mem_toFinset,boxAround,Set.mem_ofPred_eq,latticeDist,sub_zero]

theorem card_box (m:ℕ) : (box m).card=(2*m+1)^2 :=
  (Set.ncard_eq_toFinset_card _ (finite_boxAround 0 m)).symm.trans (ncard_boxAround _ _)

def raw (t:ℝ) (m:ℕ) : ℝ := ∑ x ∈ box m,(t-(siteRadius x:ℝ))

theorem grow (m:ℕ) : raw (m+1:ℕ) (m+1)=raw m m+(2*(m:ℝ)+1)^2 := by
  have sub:box m⊆box (m+1):=fun _ h=>mem_box.mpr (Nat.le_succ_of_le (mem_box.mp h))
  have cut:raw (m+1:ℕ) m=raw (m+1:ℕ) (m+1) := by
    refine Finset.sum_subset sub ?_
    intro x h hx
    have le:=mem_box.mp h
    have gt:=not_le.mp (fun h'=>hx (mem_box.mpr h'))
    have eq:siteRadius x=m+1:=by omega
    rw [eq,sub_self]
  rw [←cut]
  unfold raw
  simp only [Nat.cast_add,Nat.cast_one,show ∀a b:ℝ,a+1-b=(a-b)+1 from fun a b=>by ring,
    Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,card_box,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]

theorem exact_pyramid (m:ℕ) : raw m m=(4*(m:ℝ)^3-(m:ℝ))/3 := by
  induction m with
  | zero =>
    have H:raw 0 0=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [show siteRadius x=0 from Nat.le_zero.mp (mem_box.mp hx)];simp
    simpa only [Nat.cast_zero,zero_pow (by decide : 3≠0),mul_zero,sub_zero,zero_div] using H
  | succ m ih => rw [grow,ih];push_cast;ring

theorem raw_sandwich {t:ℝ} (tp:0≤t) :
    (4*(⌊t⌋₊:ℝ)^3-(⌊t⌋₊:ℝ))/3 ≤ raw t ⌊t⌋₊ ∧
    raw t ⌊t⌋₊ ≤ (4*((⌊t⌋₊:ℝ)+1)^3-((⌊t⌋₊:ℝ)+1))/3 := by
  let m:=⌊t⌋₊
  have tm:(m:ℝ) ≤ t:=Nat.floor_le tp
  have mt:t < (m:ℝ)+1:=Nat.lt_floor_add_one t
  change _ ≤ raw t m ∧ raw t m ≤ _
  rw [←exact_pyramid m,show (⌊t⌋₊:ℝ)+1=((m+1:ℕ):ℝ) by simp [m],←exact_pyramid (m+1)]
  refine ⟨Finset.sum_le_sum (fun _ _=>sub_le_sub_right tm _),?_⟩
  have sub:box m⊆box (m+1):=fun _ h=>mem_box.mpr (Nat.le_succ_of_le (mem_box.mp h))
  calc raw t m ≤ raw (m+1:ℕ) m := by
        apply Finset.sum_le_sum
        intro x _
        exact sub_le_sub_right (by simpa only [Nat.cast_add,Nat.cast_one] using mt.le) _
       _ ≤ raw (m+1:ℕ) (m+1) := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x hx _=>sub_nonneg.mpr (by exact_mod_cast mem_box.mp hx))

theorem pyramid_density : Tendsto (fun t:ℝ=>raw t ⌊t⌋₊ /t^3) atTop (𝓝 (4/3:ℝ)) := by
  let m (t:ℝ):=(⌊t⌋₊:ℝ)
  have f:Tendsto (fun t:ℝ=>m t/t) atTop (𝓝 1):=tendsto_nat_floor_div_atTop
  have finv:Tendsto (fun t:ℝ=>1/t) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0))
  have f':Tendsto (fun t:ℝ=>(m t+1)/t) atTop (𝓝 1) := by simpa only [add_div,add_zero] using f.add finv
  have poly (w:ℝ→ℝ) (fw:Tendsto (fun t=>w t/t) atTop (𝓝 1)) :
      Tendsto (fun t=>(4*(w t)^3-w t)/3/t^3) atTop (𝓝 (4/3:ℝ)) := by
    have g:=(((fw.pow 3).const_mul 4).sub (fw.mul (finv.pow 2))).div_const 3
    simp only [one_pow,mul_one,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at g
    refine g.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t tp
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (poly m f) (poly (fun t=>m t+1) f')
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    exact div_le_div_of_nonneg_right (raw_sandwich h.le).1 (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  exact div_le_div_of_nonneg_right (raw_sandwich h.le).2 (by positivity)

#print axioms exact_pyramid
#print axioms pyramid_density
end KiwiLean.R404.Triangular.PivotalTest