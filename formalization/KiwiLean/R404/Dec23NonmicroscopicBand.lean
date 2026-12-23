import KiwiLean.R404.Dec23SealedMassBand
import KiwiLean.R404.TriangularClippedMoments
/-! Remove both the unbounded exterior and spatially microscopic large-volume
clusters in the one-band test. The mesh exponents are those of the actual
triangular lattice, with all p-independent moments supplied at criticality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical

def macroscopicSealedBand (n m s:ℕ):Set Config:=sealedDyadicMassBand n m∩fullPlaneArm 0 s

theorem macroscopic_sealed_band_reads (n:ℕ) {m s:ℕ} (mp:0<m) (sm:s≤m):
    EventReads (finite_boxAround 0 m).toFinset (macroscopicSealedBand n m s):=by
  intro ω ν he
  have sm':(↑(finite_boxAround 0 s).toFinset:Set Site)⊆(↑(finite_boxAround 0 m).toFinset:Set Site):=by
    simp only [Set.Finite.coe_toFinset]
    exact fun _ h=>h.trans sm
  apply propext
  exact and_congr (Iff.of_eq (sealed_band_reads n mp he)) (Iff.of_eq (reads_arm_ball 0 s (he.mono sm')))

theorem microscopic_band_le_clipped_moment (p:Icc (0:ℝ) 1) {n s:ℕ} (np:0<n) (sp:0<s) (J:ℕ):
    (siteLaw p).real (dyadicFiniteVolumeBand n∩(fullPlaneArm 0 s)ᶜ) ≤
      (∫ω,truncatedVolume (s:ℝ) ω^J ∂siteLaw p)/(n:ℝ)^J:=by
  let E:={ω:Config|(n:ℝ)^J≤truncatedVolume (s:ℝ) ω^J}
  have sub:dyadicFiniteVolumeBand n∩(fullPlaneArm 0 s)ᶜ⊆E:=by
    intro ω h
    have low:=h.1.1
    have fin:clusterVolume ω≠⊤:=ne_top_of_lt (h.1.2.trans_le le_top)
    have hrad:=h.2
    rw [origin_fullPlaneArm_eq_radius sp] at hrad
    change ¬(s:ℝ≥0∞)≤clusterRadius ω at hrad
    have hs:=originCluster_subset_box_of_radius_le (Nat.cast_nonneg s)
      (show clusterRadius ω≤ENNReal.ofReal (s:ℝ) by simpa only [ENNReal.ofReal_natCast] using (lt_of_not_ge hrad).le)
    have deq:(clusterVolume ω).toNat=(originCluster ω∩latticeBox (s:ℝ)).ncard:=by
      unfold clusterVolume
      rw [Set.inter_eq_left.mpr hs,Set.ncard_def]
    have nlow:n≤(originCluster ω∩latticeBox (s:ℝ)).ncard:=by simpa only [ENat.toNat_natCast,deq] using ENat.toNat_le_toNat low fin
    change (n:ℝ)^J≤truncatedVolume (s:ℝ) ω^J
    have lr:(n:ℝ)≤truncatedVolume (s:ℝ) ω:=by unfold truncatedVolume;exact_mod_cast nlow
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) lr J
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr np) J)).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω=>pow_nonneg (truncatedVolume_nonneg s ω) J)
    (integrable_truncatedVolume_pow s J (siteLaw p)) ((n:ℝ)^J)

def microscopicMomentCost (K:ℝ) (J:ℕ):ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^(J+1)*(J:ℝ)^(J+1)*72^J

theorem microscopicMomentCost_nonneg (K:ℝ) (J:ℕ):0≤microscopicMomentCost K J:=by
  have V0:0≤volumeArmConstant K:=zero_le_one.trans (volumeArmConstant_ge_one K)
  dsimp only [microscopicMomentCost];positivity

theorem microscopic_band_power_of_arms (p:Icc (0:ℝ) 1) {K:ℝ} (K0:0≤K) {J:ℕ} (Jp:0<J)
    {b:ℝ} (bp:0<b) {n s:ℕ} (np:0<n) (sp:0<s) (small:(s:ℝ)≤b*(n:ℝ)^(1/volumeExponent))
    (arms:∀L:ℕ,0<L→(L:ℝ)≤(s:ℝ)→(siteLaw p).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤K*(L:ℝ)^(-armExponent)):
    (n:ℝ)^(5/91:ℝ)*(siteLaw p).real (dyadicFiniteVolumeBand n∩(fullPlaneArm 0 s)ᶜ)
       ≤microscopicMomentCost K J*b^(volumeExponent*(J:ℝ)-armExponent):=by
  let B:=microscopicMomentCost K J
  have B0:0≤B:=microscopicMomentCost_nonneg K J
  have n0:0<(n:ℝ):=Nat.cast_pos.mpr np
  let R:=(n:ℝ)^(1/volumeExponent)
  have Rp:0<R:=Real.rpow_pos_of_pos n0 _
  let e:=volumeExponent*(J:ℝ)-armExponent
  have e0:0≤e:=by
    have J1:1≤(J:ℝ):=by exact_mod_cast Jp
    dsimp [e,volumeExponent,armExponent]
    linarith
  have M:=integral_truncatedVolume_pow_le_clipped_scale (by exact_mod_cast sp:1≤(s:ℝ)) (by norm_num:(1:ℝ)≤1) Jp p K0 arms
  have moment:(∫ω,truncatedVolume (s:ℝ) ω^J ∂siteLaw p)≤B*(s:ℝ)^e:=by simpa only [one_mul,one_pow,mul_one] using M
  have step: (siteLaw p).real (dyadicFiniteVolumeBand n∩(fullPlaneArm 0 s)ᶜ) ≤ B*(b*R)^e/(n:ℝ)^J:=
    (microscopic_band_le_clipped_moment p np sp J).trans (div_le_div_of_nonneg_right
      (moment.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) small e0) B0)) (pow_nonneg n0.le _))
  have ratio:(n:ℝ)^(5/91:ℝ)*R^e=(n:ℝ)^J:=by
    dsimp only [R]
    rw [←Real.rpow_mul n0.le,←Real.rpow_add n0,←Real.rpow_natCast]
    congr 1
    dsimp only [e,armExponent,volumeExponent]
    ring
  calc _ ≤ (n:ℝ)^(5/91:ℝ)*(B*(b*R)^e/(n:ℝ)^J):=mul_le_mul_of_nonneg_left step (Real.rpow_nonneg n0.le _)
       _ = (B*b^e)*((n:ℝ)^(5/91:ℝ)*R^e)/(n:ℝ)^J:=by rw [Real.mul_rpow bp.le Rp.le];ring
       _ = _:=by rw [ratio,mul_div_cancel_right₀ _ (pow_pos n0 _).ne']

/-- Removing large-volume clusters of spatial radius below b n^(48/91) costs
an arbitrarily high *positive* power of b. At all orders J≥1 the moment is for
the actual finite triangular volume inside the box. -/
theorem critical_microscopic_band_power {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {J:ℕ} (Jp:0<J):
    ∃ B:ℝ,0≤B ∧ ∀ {b:ℝ},0<b→∀ {n s:ℕ},0<n→0<s→(s:ℝ)≤b*(n:ℝ)^(1/volumeExponent)→
       (n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n∩(fullPlaneArm 0 s)ᶜ)
       ≤B*b^(volumeExponent*(J:ℝ)-armExponent):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit hc disk
  exact ⟨microscopicMomentCost K J,microscopicMomentCost_nonneg K J,
    fun _ bp _ _ np sp small=>microscopic_band_power_of_arms critical Kp.le Jp bp np sp small (fun L lp _=>(arms L lp).2)⟩

#print axioms macroscopic_sealed_band_reads
#print axioms microscopic_band_le_clipped_moment
#print axioms critical_microscopic_band_power
end KiwiLean.R404.Triangular.RecordCross
end
