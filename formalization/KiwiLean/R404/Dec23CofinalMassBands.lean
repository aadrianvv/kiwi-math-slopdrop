import KiwiLean.R404.Dec23WeakBandOccupation
import KiwiLean.R404.Dec23CriticalDyadicBand
import KiwiLean.R404.Dec23DirectCriticalTail
/-! Critical leading lattice law from ordinary weak convergence of one
bounded-domain unrooted cluster statistic on a cofinal sequence of excisions.
The limiting laws need not be coupled, and their means are not assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def volumeRadius (n:ℕ):ℝ:=(n:ℝ)^(1/volumeExponent)
def massInnerIndex (h n:ℕ):ℕ:=⌊volumeRadius n/(8*(h:ℝ))⌋₊
def massOuterIndex (h n:ℕ):ℕ:=⌈(h:ℝ)*volumeRadius n⌉₊

theorem scalar_limit_of_cofinal_approximations (a:ℕ→ℝ) (err:ℕ→ℝ) (zero:Tendsto err atTop (𝓝 0))
    (near:∀ h:ℕ,0<h→∃ f:ℕ→ℝ,∃ L:ℝ,Tendsto f atTop (𝓝 L) ∧ ∀ᶠ n:ℕ in atTop,|a n-f n|≤err h):
    ∃ L:ℝ,Tendsto a atTop (𝓝 L):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨h,hh,lo⟩:=((zero.eventually (eventually_lt_nhds (show (0:ℝ)<ε/4 by positivity))).and (eventually_gt_atTop 0)).exists
  obtain ⟨f,L,hf,close⟩:=near h lo
  obtain ⟨N,H⟩:=eventually_atTop.mp (close.and (Metric.tendsto_nhds.mp hf (ε/4) (by positivity)))
  refine ⟨N,?_⟩
  intro m hm n hn
  obtain ⟨m1,m2⟩:=H m hm
  obtain ⟨n1,n2⟩:=H n hn
  calc dist (a m) (a n) ≤ dist (a m) (f m)+dist (f m) L+dist L (f n)+dist (f n) (a n):=by
         have e₁:=dist_triangle (a m) (f m) L;have e₂:=dist_triangle L (f n) (a n);have e₃:=dist_triangle (a m) L (a n);linarith
       _ < _:=by rw [dist_comm L (f n),dist_comm (f n) (a n)];rw [←Real.dist_eq] at m1 n1;linarith

/-- The apertures may be chosen at continuity levels of the unmarked
continuum ensemble. In particular no hypothesis that any predetermined
radius avoids an atom of a cluster-area measure is needed. -/
def OrdinaryBandApertures : Prop :=
  ∀ h:ℕ,0<h→∃ β A:ℝ,0<β ∧ β≤1/(8*(h:ℝ)) ∧ (h:ℝ)≤A ∧
    ∃ ν:ProbabilityMeasure ℝ,Tendsto (fun n:ℕ=>spatialBandLaw critical 0 n
       ⌈A*volumeRadius n⌉₊ ⌊β*volumeRadius n⌋₊) atTop (𝓝 ν)

theorem cofinal_critical_unrooted_band {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (ordinary:OrdinaryBandApertures):
    ∃ a:ℝ,Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)) atTop (𝓝 a):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit hc disk
  obtain ⟨K',K'p,big⟩:=critical_sealed_band_cutoff_from_disk hc disk
  obtain ⟨B,B0,tiny⟩:=critical_microscopic_band_power hc disk (J:=1) (by decide)
  let e:=volumeExponent-armExponent
  have ep:0<e:=by norm_num [e,volumeExponent,armExponent]
  let err:=fun h:ℕ=>K'*(h:ℝ)^(-armExponent)+B*(h:ℝ)^(-e)
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,mul_zero,add_zero] using (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul K').add (((tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop).const_mul B)
  apply scalar_limit_of_cofinal_approximations _ err zero
  intro h hp
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have h1:1≤(h:ℝ):=by exact_mod_cast hp
  obtain ⟨β,A,βp,βsmall,Alow,ν,hν⟩:=ordinary h hp
  have Ap:0<A:=hr.trans_le Alow
  let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
  let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
  let b:ℝ:=β/2
  have bpos:0<b:=half_pos βp
  have inf:Tendsto volumeRadius atTop atTop:=(tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  have window:∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ b*volumeRadius n≤(t n:ℝ) ∧ ((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
    filter_upwards [inf.eventually_ge_atTop (2/β),eventually_gt_atTop (0:ℕ)] with n rlow np
    have rp:0<volumeRadius n:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
    have x0:0<β*volumeRadius n:=mul_pos βp rp
    have x2:2≤β*volumeRadius n:=by simpa only [mul_comm] using (div_le_iff₀ βp).mp rlow
    have tlo:β*volumeRadius n<(t n:ℝ)+1:=Nat.lt_floor_add_one _
    have thi:(t n:ℝ)≤β*volumeRadius n:=Nat.floor_le x0.le
    have ml:A*volumeRadius n≤(m n:ℝ):=Nat.le_ceil _
    have mpos:0<m n:=by exact_mod_cast (mul_pos Ap rp).trans_le ml
    have tpos:0<t n:=by exact_mod_cast (show (0:ℝ)<(t n:ℝ) by linarith only [x2,tlo])
    have cost:((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
      push_cast
      calc _ ≤ (3*β)*volumeRadius n:=by linarith only [thi]
           _ ≤ _:=by
             apply mul_le_mul_of_nonneg_right _ rp.le
             calc 3*β≤3*(1/(8*(h:ℝ))):=by linarith only [βsmall]
                  _ ≤ _:=by field_simp [hr.ne'];norm_num
    have cap:3*t n≤m n:=by
      have hI:(1/(h:ℝ))≤h:=((div_le_one hr).mpr h1).trans h1
      exact_mod_cast cost.trans ((mul_le_mul_of_nonneg_right (hI.trans Alow) rp.le).trans ml)
    have low:b*volumeRadius n≤(t n:ℝ):=by
      have Eq:b*volumeRadius n=(β*volumeRadius n)/2:=by dsimp only [b];ring
      rw [Eq];linarith only [tlo,x2]
    exact ⟨mpos,tpos,cap,low,cost⟩
  have arm (x:Site) (L:ℕ) (lp:0<L):(siteLaw critical).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius lp];exact (arms _ lp).2
  have mean:=macroscopic_band_of_ordinary_law 0 m t Kp.le bpos (window.mono
    (fun n H=>⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun x L lp _=>arm x L lp⟩)) hν
  refine ⟨_,_,mean,?_⟩
  filter_upwards [window,eventually_gt_atTop (0:ℕ)] with n ⟨mp,tp,cover,_,cost⟩ np
  let z:ℝ:=(n:ℝ)^(5/91:ℝ)
  let P: Set Config→ℝ:=(siteLaw critical).real
  let D:=dyadicFiniteVolumeBand n
  let S:=sealedDyadicMassBand n (m n)
  let A:=macroscopicSealedBand n (m n) (3*t n)
  let U:=D∩(fullPlaneArm 0 (3*t n))ᶜ
  have zz:0≤z:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have sub:S⊆A∪U:=by
    intro ω hw
    by_cases sm:ω∈fullPlaneArm 0 (3*t n)
    · exact Or.inl ⟨hw,sm⟩
    · exact Or.inr ⟨hw.1,sm⟩
  have price:P S-P A≤P U:=sub_le_iff_le_add'.mpr ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le ..))
  have sub':A⊆D:=fun _ hA=>hA.1.1
  have sg:0≤P D-P A:=sub_nonneg.mpr (measureReal_mono sub' (measure_ne_top _ _))
  have sg':0≤P D-P S:=sub_nonneg.mpr (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have large:z*(P D-P S)≤K'*(h:ℝ)^(-armExponent):=by
    have e:z*(P D-P S)≤K'*A^(-armExponent):=by simpa only [abs_of_nonneg sg'] using big Ap np
    exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr Alow (by norm_num [armExponent])) K'p.le)
  have small:z*P U≤B*(h:ℝ)^(-e):=by
    have H:=tiny (one_div_pos.mpr hr) np (show 0<3*t n by omega) cost
    simpa only [Nat.cast_one,mul_one,one_div,Real.inv_rpow hr.le,←Real.rpow_neg hr.le] using H
  change |z*P D-z*P A|≤_
  rw [←mul_sub,abs_of_nonneg (mul_nonneg zz sg)]
  calc _ = z*(P D-P S)+z*(P S-P A):=by ring
       _ ≤ _:=add_le_add large ((mul_le_mul_of_nonneg_left price zz).trans small)

/-- The ranked leading formula at zero, with *no assumed root-marked limit*.
The input is ordinary convergence in law of bounded-domain unrooted
macroscopic cluster occupations, tested only at cofinal apertures. -/
theorem critical_leading_of_ordinary_mass_bands {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (ordinary:OrdinaryBandApertures):
    ∃ cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨a,hs⟩:=cofinal_critical_unrooted_band hc disk ordinary
  let d:ℝ:=1-(2:ℝ)^(-(5/91:ℝ))
  have dp:0<d:=sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let cV:=a/d
  have sc:(1-(2:ℝ)^(-(5/91:ℝ)))*cV=a:=by change d*(a/d)=a;field_simp [dp.ne']
  have tail:=(critical_tail_amplitude_iff_one_band (cV:=cV) hc disk).mpr (sc.symm ▸ hs)
  obtain ⟨b,B,bp,_,lo⟩:=critical_finite_tail_two_sided_from_disk hc disk
  have low: b≤cV:=by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tail
    filter_upwards [lo,eventually_gt_atTop (0:ℕ)] with n nn np
    have e:=nn.1
    rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _)] at e
    simpa only [mul_comm] using e
  exact ⟨cV,bp.trans_le low,tail,by simpa only [show (1+5/91:ℝ)=96/91 by norm_num] using (critical_mass_limit_iff_tail_limit hc disk).mpr tail⟩

#print axioms cofinal_critical_unrooted_band
#print axioms critical_leading_of_ordinary_mass_bands
end KiwiLean.R404.Triangular.RecordCross
end
