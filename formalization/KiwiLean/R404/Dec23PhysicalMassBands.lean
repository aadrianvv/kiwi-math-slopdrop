import KiwiLean.R404.Dec23CriticalLocalUpper
import KiwiLean.R404.Dec23FinitePhysicalTail

/-! No assumption that a continuum area law has no atoms: in the actual
critical lattice, an h-site-wide boundary strip at any target k≥n costs
at most C h/n in the full n^(5/91)-scaled mass. This lets one use genuinely
continuous windows in macroscopic occupied-area tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def volumeCardinalInterval (k h:ℕ):Set Config:={ω|(k:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<((k+h:ℕ):ℕ∞)}

theorem exact_cardinal_interval_sum (p:Icc (0:ℝ) 1) (k h:ℕ):
    (siteLaw p).real (volumeCardinalInterval k h)=∑i∈Finset.range h,fullVolumeMass p (k+i):=by
  let A:=fun i:ℕ=>{ω:Config|clusterVolume ω=((k+i:ℕ):ℕ∞)}
  have me (i:ℕ):MeasurableSet (A i):=measurable_clusterVolume (measurableSet_singleton _)
  have dis:((Finset.range h:Finset ℕ):Set ℕ).PairwiseDisjoint A:=by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    have e:((k+i:ℕ):ℕ∞)=((k+j:ℕ):ℕ∞):=hi.symm.trans hj
    exact ne (Nat.add_left_cancel (by exact_mod_cast e))
  have eq:volumeCardinalInterval k h=⋃i∈Finset.range h,A i:=by
    ext ω
    constructor
    · rintro ⟨hl,hu⟩
      have fin:clusterVolume ω≠⊤:=ne_top_of_lt (hu.trans_le le_top)
      have low:k≤(clusterVolume ω).toNat:=by simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hl fin
      have up:(clusterVolume ω).toNat<k+h:=by
        have lt:(((clusterVolume ω).toNat:ℕ):ℕ∞)<((k+h:ℕ):ℕ∞):=by simpa only [ENat.natCast_toNat fin] using hu
        exact_mod_cast lt
      refine Set.mem_iUnion₂.mpr ⟨(clusterVolume ω).toNat-k,Finset.mem_range.mpr (by omega),?_⟩
      change clusterVolume ω=((k+((clusterVolume ω).toNat-k):ℕ):ℕ∞)
      rw [show k+((clusterVolume ω).toNat-k)=(clusterVolume ω).toNat by omega,ENat.natCast_toNat fin]
    · intro hw
      obtain ⟨i,hi,ai⟩:=Set.mem_iUnion₂.mp hw
      have le:0≤i:=Nat.zero_le _
      have lt:=Finset.mem_range.mp hi
      change clusterVolume ω=((k+i:ℕ):ℕ∞) at ai
      change (k:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<((k+h:ℕ):ℕ∞)
      rw [ai]
      exact ⟨by exact_mod_cast (show k≤k+i by omega),by exact_mod_cast (show k+i<k+h by omega)⟩
  rw [eq,measureReal_biUnion_finset dis (fun i _=>me i) (fun _ _=>measure_ne_top _ _)]
  rfl

theorem critical_mass_band_boundary_uniform {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,∀ k:ℕ,n≤k→∀h:ℕ,
      (n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (volumeCardinalInterval k h)≤B*((h:ℝ)/(n:ℝ)):=by
  obtain ⟨B,hB,upper⟩:=critical_local_difference_upper_from_disk hc disk 0
  obtain ⟨N,U⟩:=eventually_atTop.mp upper
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n nN np k nk h
  have nr:0<(n:ℝ):=Nat.cast_pos.mpr np
  let a:ℝ:=5/91
  have ex (i:ℕ):fullVolumeMass critical (k+i)≤B/((n:ℝ)^(1+a)):=by
    have ge:n≤k+i:=by omega
    have f0:0≤fullVolumeMass critical (k+i):=measureReal_nonneg
    have u:((k+i:ℕ):ℝ)^(1+a)*fullVolumeMass critical (k+i)≤B:=by
      simpa only [Nat.cast_zero,add_zero,diff,abs_of_nonneg f0] using U (k+i) (nN.trans ge)
    have powl:(n:ℝ)^(1+a)≤((k+i:ℕ):ℝ)^(1+a):=Real.rpow_le_rpow nr.le (by exact_mod_cast ge) (by norm_num [a])
    apply (le_div_iff₀ (Real.rpow_pos_of_pos nr _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right powl f0).trans u
  rw [exact_cardinal_interval_sum]
  calc _ ≤ (n:ℝ)^a*(∑_i∈Finset.range h,B/(n:ℝ)^(1+a)):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>ex i)) (Real.rpow_nonneg nr.le _)
       _ = _:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Real.rpow_add nr,Real.rpow_one];field_simp [(Real.rpow_pos_of_pos nr a).ne',nr.ne']

#print axioms exact_cardinal_interval_sum
#print axioms critical_mass_band_boundary_uniform
end KiwiLean.R404.Triangular.RecordCross
end
