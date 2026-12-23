import KiwiLean.R404.Dec23LogFreeTailVariation
import KiwiLean.R404.Dec23FinitePhysicalTail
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
      · simpa only [A,ite_eq_right hj,Set.notMem_empty] using b
    · simpa only [A,ite_eq_right hk,Set.notMem_empty] using a
  have union:(⋃k,A k)=trueSizes ((fun k:ℕ=>n+k) '' S):=by
    ext w
    constructor
    · intro hw;obtain ⟨k,ak⟩:=mem_iUnion.mp hw
      by_cases hk:k∈S
      · exact ⟨n+k,⟨k,hk,rfl⟩,by simpa only [A,ite_eq_left hk,mem_ofPred_eq] using ak⟩
      · exact (show False by simpa only [A,ite_eq_right hk,Set.notMem_empty] using ak).elim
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