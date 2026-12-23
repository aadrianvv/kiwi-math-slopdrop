import KiwiLean.R404.Dec23LogFreeTailVariation
import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.Dec23AllDiskObservables
import KiwiLean.R404.TriangularArmTranslation
/-! Strengthen uniform cutoff event comparison to the full variation of
the atomic tails, retaining the two actual infinite-volume Bernoulli laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Filter Finset Set Function Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

theorem hasSum_selected (p:Icc (0:ℝ) 1)(n:ℕ)(S:Set ℕ):
    HasSum (fun k:ℕ=>if k∈S then fullVolumeMass p (n+k) else 0)
      ((siteLaw p).real (trueSizes ((fun k:ℕ=>n+k) '' S))):=by
  let A(k:ℕ):Set Config:=if k∈S then {w|clusterVolume w=((n+k:ℕ):ℕ∞)} else ∅
  have meas(k:ℕ):MeasurableSet (A k):=by
    by_cases h:k∈S
    · simp only [A,ite_eq_left h];exact measurable_clusterVolume (measurableSet_singleton _)
    · simp only [A,ite_eq_right h];exact MeasurableSet.empty
  have dis:Pairwise (Disjoint on A):=by
    intro k j ne
    apply Set.disjoint_left.mpr
    intro w a b
    by_cases hk:k∈S
    · by_cases hj:j∈S
      · have sa:clusterVolume w=((n+k:ℕ):ℕ∞):=by simpa only [A,ite_eq_left hk,mem_ofPred_eq] using a
        have sb:clusterVolume w=((n+j:ℕ):ℕ∞):=by simpa only [A,ite_eq_left hj,mem_ofPred_eq] using b
        exact ne (Nat.add_left_cancel (by exact_mod_cast sa.symm.trans sb))
      · simp only [A,ite_eq_right hj,Set.notMem_empty] at b
    · simp only [A,ite_eq_right hk,Set.notMem_empty] at a
  have union:(⋃k,A k)=trueSizes ((fun k:ℕ=>n+k) '' S):=by
    ext w
    constructor
    · intro hw;obtain ⟨k,ak⟩:=mem_iUnion.mp hw
      by_cases hk:k∈S
      · exact ⟨n+k,⟨k,hk,rfl⟩,by simpa only [A,ite_eq_left hk,mem_ofPred_eq] using ak⟩
      · simp only [A,ite_eq_right hk,Set.notMem_empty] at ak
    · rintro ⟨_,⟨k,hk,rfl⟩,eq⟩
      exact mem_iUnion.mpr ⟨k,by simpa only [A,ite_eq_left hk,mem_ofPred_eq] using eq⟩
  let μ:=siteLaw p
  have E:μ (⋃k,A k)=∑'k,μ (A k):=measure_iUnion dis meas
  have finite:(∑'k,μ (A k))≠⊤:=E ▸ measure_ne_top μ _
  have actual(k:ℕ):(if k∈S then fullVolumeMass p (n+k) else 0)=(μ (A k)).toReal:=by
    by_cases h:k∈S
    · simp only [A,ite_eq_left h];rfl
    · simp only [A,ite_eq_right h,measure_empty,ENNReal.toReal_zero]
  simp_rw [actual]
  change HasSum _ ((μ (trueSizes ((fun k:ℕ=>n+k) '' S))).toReal)
  rw [←union,E,ENNReal.tsum_toReal_eq (fun k=>measure_ne_top μ (A k))]
  exact ENNReal.hasSum_toReal finite

def upSet (p:Icc (0:ℝ) 1)(n:ℕ):Set ℕ:={k|fullVolumeMass critical (n+k)≤fullVolumeMass p (n+k)}

def signedSize (p:Icc (0:ℝ) 1)(n:ℕ)(S:Set ℕ):ℝ:=
  (siteLaw p).real (trueSizes ((fun k:ℕ=>n+k) '' S))-(siteLaw critical).real (trueSizes ((fun k:ℕ=>n+k) '' S))

def tailL1 (p:Icc (0:ℝ) 1)(n:ℕ):ℝ:=signedSize p n (upSet p n)-signedSize p n (upSet p n)ᶜ

theorem hasSum_absolute_mass_difference (p:Icc (0:ℝ) 1)(n:ℕ):
    HasSum (fun k:ℕ=>|fullVolumeMass p (n+k)-fullVolumeMass critical (n+k)|) (tailL1 p n):=by
  let S:=upSet p n
  have a:=(hasSum_selected p n S).sub (hasSum_selected critical n S)
  have b:=(hasSum_selected p n Sᶜ).sub (hasSum_selected critical n Sᶜ)
  refine (a.sub b).congr_fun ?_
  intro k
  by_cases h:k∈S
  · have g:fullVolumeMass critical (n+k)≤fullVolumeMass p (n+k):=h
    simp [h,abs_of_nonneg (sub_nonneg.mpr g)]
  · have g:fullVolumeMass p (n+k)≤fullVolumeMass critical (n+k):=le_of_lt (lt_of_not_ge h)
    simp [h,abs_of_nonpos (sub_nonpos.mpr g)]

theorem log_free_scaled_tail_l1 {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*tailL1 (p n) n) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε ep
  have H:=uniform_tail_total_variation cp lim p small (ε/2) (by positivity)
  filter_upwards [H] with n hn
  let f(k:ℕ):=n+k
  let s:=(n:ℝ)^(5/91:ℝ)
  let U:=upSet (p n) n
  have bound(S:Set ℕ):s*|signedSize (p n) n S|<ε/2:=by
    exact hn (f '' S) (by rintro _ ⟨k,_,rfl⟩;exact Nat.le_add_right _ _)
  have A:=bound U
  have B:=bound Uᶜ
  have sq0:0≤s:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg sq0]
  have est:=mul_le_mul_of_nonneg_left (abs_sub (signedSize (p n) n U) (signedSize (p n) n Uᶜ)) sq0
  rw [mul_add] at est
  exact est.trans_lt (by linarith only [A,B])

#print axioms hasSum_selected
#print axioms hasSum_absolute_mass_difference
#print axioms log_free_scaled_tail_l1
end KiwiLean.R404.Triangular.BoardExposure
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def maxHit (l:ℕ):Finset (Leaf (diskBoard (2*(l:ℝ))) {0}):=
  Finset.univ.filter (fun a=>∃x∈a.val,l≤latticeDist 0 x)

theorem maxHit_eq (l:ℕ):eventOf (maxHit l)=fullPlaneArm 0 l:=by
  ext ω
  change reading (diskBoard (2*(l:ℝ))) {0} ω∈maxHit l ↔ _
  simp only [maxHit,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,far⟩
    obtain ⟨z,zz,q⟩:=mem_reached.mp hx
    have e:z=0:=Finset.mem_singleton.mp zz;subst z
    exact ⟨x,far,q.mono inter_subset_left⟩
  · intro h
    obtain ⟨x,dist,w⟩:=fullPlaneArm_iff_localized.mp h
    refine ⟨x,mem_reached.mpr ⟨0,Finset.mem_singleton_self _,w.mono (inter_subset_inter Subset.rfl ?_)⟩,dist.ge⟩
    rw [diskBoard_eq]
    intro y hy
    have ly:siteRadius y≤l:=by simpa only [boxAround,latticeDist,sub_zero,Set.mem_ofPred_eq] using hy
    have radius:=euclideanRadius_le_two_siteRadius y
    change euclideanRadius y<2*(l:ℝ)+1
    have ly':(siteRadius y:ℝ)≤l:=by exact_mod_cast ly
    linarith

theorem log_free_translated_arms {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃e k K:ℝ,0<e ∧ 0<k ∧ 0<K ∧ ∀l:ℕ,0<l→∀p:Icc (0:ℝ) 1,
      |2*(p:ℝ)-1| *(l:ℝ)^(91/96:ℝ)≤e → ∀z:Site,
      k*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm z l) ∧
      (siteLaw p).real (fullPlaneArm z l) ≤ K*(l:ℝ)^(-armExponent):=by
  obtain ⟨A,b,Ap,bp,ref⟩:=critical_box_arms_from_disk_limit cp lim
  obtain ⟨C,Cp,H⟩:=all_disk_readouts_from_critical_arm cp lim
  let T:ℝ:=(2:ℝ)^armExponent
  let D:ℝ:=C*2^(91/96:ℝ)
  have Tp:0<T:=Real.rpow_pos_of_pos (by norm_num) _
  have Dp:0<D:=mul_pos Cp (Real.rpow_pos_of_pos (by norm_num) _)
  let e:=min (1/2:ℝ) (min 1 (sqrt (T*b)/2)/D)
  have ep:0<e:=lt_min (by norm_num) (div_pos (lt_min zero_lt_one (half_pos (sqrt_pos.mpr (mul_pos Tp bp)))) Dp)
  let k:=b/4
  let K:ℝ:=(sqrt (T*A)+1)^2/T
  have Kp:0<K:=div_pos (sq_pos_of_pos (by linarith only [sqrt_nonneg (T*A)])) Tp
  refine ⟨e,k,K,ep,by dsimp only [k];positivity,Kp,?_⟩
  intro l lp p small z
  let f(q:Icc (0:ℝ) 1):ℝ:=(siteLaw q).real (fullPlaneArm 0 l)
  have l0:0<(l:ℝ):=Nat.cast_pos.mpr lp
  have l1:1≤(l:ℝ):=by exact_mod_cast lp
  let L:=(l:ℝ)^armExponent
  have Lp:0<L:=Real.rpow_pos_of_pos l0 _
  have bnd:=ref l lp
  rw [←origin_fullPlaneArm_eq_radius lp] at bnd
  rw [Real.rpow_neg l0.le,←div_eq_mul_inv,←div_eq_mul_inv,div_le_iff₀ Lp,le_div_iff₀ Lp] at bnd
  have B0:b≤L*f critical:=by simpa only [mul_comm] using bnd.1
  have B1:L*f critical≤A:=by simpa only [mul_comm] using bnd.2
  have smallBias:|2*(p:ℝ)-1|≤1/2:=(le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow l1 (by norm_num))).trans (small.trans (min_le_left _ _))
  have Dsmall:D*(|2*(p:ℝ)-1| *(l:ℝ)^(91/96:ℝ))≤min 1 (sqrt (T*b)/2):=by
    simpa only [mul_comm D] using (le_div_iff₀ Dp).mp (small.trans (min_le_right _ _))
  have bound:=H (2*(l:ℝ)) (by linarith) (maxHit l) p smallBias
  rw [maxHit_eq,Real.mul_rpow (by norm_num:(0:ℝ)≤2) l0.le,Real.mul_rpow (by norm_num:(0:ℝ)≤2) l0.le] at bound
  have price:|sqrt (T*(L*f p))-sqrt (T*(L*f critical))|≤min 1 (sqrt (T*b)/2):=by
    refine le_trans ?_ Dsmall
    convert bound using 1 <;> dsimp only [T,L,f,D] <;> ring
  have near:=abs_le.mp price
  have rootLo:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left B0 Tp.le)
  have rootHi:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left B1 Tp.le)
  have lo:sqrt (T*b)/2≤sqrt (T*(L*f p)):=by linarith only [rootLo,near.1,min_le_right (1:ℝ) (sqrt (T*b)/2)]
  have hi:sqrt (T*(L*f p))≤sqrt (T*A)+1:=by linarith only [rootHi,near.2,min_le_left (1:ℝ) (sqrt (T*b)/2)]
  have non:0≤T*(L*f p):=mul_nonneg Tp.le (mul_nonneg Lp.le measureReal_nonneg)
  have loSq:=(sq_le_sq₀ (div_nonneg (sqrt_nonneg (T*b)) (by norm_num)) (sqrt_nonneg _)).mpr lo
  have hiSq:=(sq_le_sq₀ (sqrt_nonneg _) (by linarith only [sqrt_nonneg (T*A)])).mpr hi
  rw [Real.sq_sqrt non] at loSq hiSq
  rw [fullPlaneArm_measureReal_eq_origin,Real.rpow_neg l0.le,←div_eq_mul_inv,←div_eq_mul_inv,div_le_iff₀ Lp,le_div_iff₀ Lp]
  change k≤f p*L ∧ f p*L≤K
  constructor
  · apply le_of_mul_le_mul_left _ Tp
    dsimp only [k];nlinarith only [loSq,Real.sq_sqrt (mul_nonneg Tp.le bp.le)]
  · apply (le_div_iff₀ Tp).mpr
    nlinarith only [hiSq]

#print axioms maxHit_eq
#print axioms log_free_translated_arms
end KiwiLean.R404.Triangular.BoardExposure