import KiwiLean.R404.BlockGrid

/-! A fixed mesh for enlarged pivotal blocks. Summation over the centre
cancels the translations and costs only the cardinality of this mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal ArmMenger
open scoped Classical

@[irreducible] def offsets (k : ℤ) : Finset Site := Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k

theorem mem_offsets {k : ℤ} {i : Site} :
    i ∈ offsets k ↔ (-k ≤ i.1 ∧ i.1 ≤ k) ∧ -k ≤ i.2 ∧ i.2 ≤ k := by
  simp [offsets]

def shift (z i : Site) (t : ℕ) : Site := z + (i.1*t,i.2*t)

private theorem mesh_line {t : ℕ} (tp : 0 < t) (u v : ℤ)
    (bound : (u-v).natAbs ≤ 104*t) :
    ∃ i : ℤ, (-104 ≤ i ∧ i ≤ 104) ∧ (u-(v+i*t)).natAbs ≤ t := by
  have pos : 0 < (t:ℤ) := by exact_mod_cast tp
  refine ⟨(u-v)/(t:ℤ),⟨?_,?_⟩,?_⟩
  · rw [Int.le_ediv_iff_mul_le pos]
    omega
  · have := (Int.ediv_lt_iff_lt_mul pos (a:=u-v) (b:=105))
    omega
  have a := Int.emod_add_mul_ediv (u-v) (t:ℤ)
  have := Int.emod_lt_of_pos (u-v) pos
  have := Int.emod_nonneg (u-v) pos.ne'
  rw [mul_comm _ (t:ℤ)]
  omega

theorem offset_cover (z : Site) {t : ℕ} (tp : 0 < t) :
    boxAround z (104*t) ⊆ ⋃ i ∈ offsets 104, boxAround (shift z i t) t := by
  intro x hx
  obtain ⟨a,b⟩ := max_le_iff.mp (show max (x.1-z.1).natAbs (x.2-z.2).natAbs ≤ 104*t from hx)
  obtain ⟨i,hi,xi⟩ := mesh_line tp _ _ a
  obtain ⟨j,hj,xj⟩ := mesh_line tp _ _ b
  exact mem_iUnion₂.mpr ⟨(i,j),mem_offsets.mpr ⟨hi,hj⟩,
    max_le xi xj⟩

theorem shift_zone {r t d : ℕ} {i z : Site} (hi : i ∈ offsets 104) (hz : z ∈ zone r d) :
    shift z i t ∈ zone r (d+104*t) := by
  simp only [mem_offsets,zone,Finset.mem_product,Finset.mem_Icc] at hi hz ⊢
  have lim (v : ℤ) (hv : -104 ≤ v ∧ v ≤ 104) :
      -104*(t:ℤ) ≤ v*t ∧ v*t ≤ 104*(t:ℤ) :=
    ⟨mul_le_mul_of_nonneg_right hv.1 (by positivity),mul_le_mul_of_nonneg_right hv.2 (by positivity)⟩
  have := lim _ hi.1
  have := lim _ hi.2
  simp only [shift,Prod.fst_add,Prod.snd_add]
  omega

theorem zone_deep {r t d : ℕ} {z : Site} (hz : z ∈ zone r d) (safe : d+t < r) :
    innerBlock (4*r) z t ∧ ∀ x ∈ boxAround z t, 0 < x.2 ∧ x.2 < ((4*r:ℕ):ℤ) := by
  simp only [zone,Finset.mem_product,Finset.mem_Icc] at hz
  constructor <;> intro x hx <;>
    simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,
      max_le_iff] at hx
  · simp only [axisRectangle,Set.mem_prod,mem_Icc]
    omega
  omega

theorem zone_enlarge {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ (r t d : ℕ), 0 < t → d+104*t < r →
    ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ))*(t:ℝ)^(3/4:ℝ) ≤ b →
    blockSum p r (26*t) d ≤ K * blockSum p r t (d+104*t) := by
  obtain ⟨b,K,bp,kp,enlarge⟩ := uniform_enlargement disks papers env
  let L : ℝ := (104:ℝ)^(3/4:ℝ)
  have lp : 0 < L := by unfold L; positivity
  have size : 0 < (offsets 104).card := Finset.card_pos.mpr ⟨(0,0),by simp [mem_offsets]⟩
  refine ⟨b/L,K*(offsets 104).card,div_pos bp lp,by positivity,?_⟩
  intro r t d tp safe p pc dose
  have bound : (1/2-(p:ℝ)) * ((104*t:ℕ):ℝ)^(3/4:ℝ) ≤ b := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 104) (Nat.cast_nonneg _),mul_left_comm]
    exact (mul_comm _ _).trans_le ((le_div_iff₀ lp).mp dose)
  have one (z : Site) (hz : z ∈ zone r d) :
      blockMass p r (26*t) z ≤ K * ∑ i ∈ offsets 104, blockMass p r t (shift z i t) := by
    have e := enlarge (4*r) (104*t) z (by omega) (zone_deep hz safe).1 p pc bound (offsets 104)
      (fun i => boxAround (shift z i t) t) (offset_cover z tp)
    rw [show 104*t/4 = 26*t by omega] at e
    exact e
  apply (Finset.sum_le_sum one).trans
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ kp.le
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  let f := fun z => shift z i t
  have inj : Function.Injective f := fun _ _ h => add_right_cancel h
  change ∑ z ∈ zone r d, blockMass p r t (f z) ≤ _
  rw [← Finset.sum_image (f:=blockMass p r t) inj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr fun _ h => shift_zone hi h) (fun _ _ _ => measureReal_nonneg)

#print axioms zone_enlarge
end KiwiLean.R404.Triangular.Nolin.Gates
