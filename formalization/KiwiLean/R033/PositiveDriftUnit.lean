import KiwiLean.R033.PositiveDrift
import Mathlib.Probability.Independence.InfinitePi

/-! Positive-drift Kac coefficients: nonvanishing on the whole closed
positive unit interval has uniformly positive probability, even
simultaneously for all truncation degrees. An infinite-horizon statement
for iid integrable coefficients, including asymmetric and atomic laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem iid_reindexed_law (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) {k:ℕ → ℕ} (inj:Function.Injective k):
    IdentDistrib (fun ω i=>a (k i) ω) (fun ω i=>a i ω) μ μ:=by
  refine ⟨(Measurable.of_eval (fun i=>ma (k i))).aemeasurable,(Measurable.of_eval ma).aemeasurable,?_⟩
  rw [(ind.precomp inj).map_fun_eq_infinitePi_map (fun i=>ma (k i)),ind.map_fun_eq_infinitePi_map ma]
  congr 1;funext i;exact (iid (k i)).map_eq.trans (iid i).map_eq.symm

def floorSet (G:ℕ):Set (ℕ → ℝ):={u|∀n,-(G:ℝ) ≤ pref u n}

theorem floorSet_measurable (G:ℕ):MeasurableSet (floorSet G):=by
  have E:floorSet G=⋂n:ℕ,{u:ℕ → ℝ|-(G:ℝ) ≤ pref u n}:=by ext;simp [floorSet]
  rw [E];apply MeasurableSet.iInter;intro n
  apply measurableSet_le measurable_const
  unfold pref;fun_prop

def headPass (a:ℕ → Ω → ℝ) (L:ℕ) (r:ℝ):Set Ω:={ω|∀i,i < L  → r ≤ a i ω}

omit [IsProbabilityMeasure μ] in
theorem headPass_floor_product (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) (L G:ℕ) (r:ℝ):
    μ (headPass a L r ∩ prefixFloor (fun j=>a (L+j)) G)=
       (μ (a 0 ⁻¹' Ici r))^L* μ (prefixFloor a G):=by
  let I:Set ℕ:=Set.Iio L;let J:Set ℕ:=Set.Ici L
  let A:Set (I → ℝ):=⋂i:I, (fun v:I → ℝ=>v i)⁻¹' Ici r
  let B:Set (J → ℝ):=(fun v:J → ℝ=>fun j:ℕ=>v ⟨L+j,Nat.le_add_right L j⟩)⁻¹' floorSet G
  have maA:MeasurableSet A:=MeasurableSet.iInter fun i=>(measurable_pi_apply i) measurableSet_Ici
  have maB:MeasurableSet B:=(Measurable.of_eval (fun i=>measurable_pi_apply (⟨L+i,Nat.le_add_right L i⟩:J))) (floorSet_measurable G)
  have D:Disjoint I J:=by
    apply Set.disjoint_left.mpr
    intro x hx hj
    change x < L at hx
    change L ≤ x at hj
    omega
  have EQ:=(ind.indepFun_set I J D ma).measure_inter_preimage_eq_mul A B maA maB
  have E:(fun ω (i:I)=>a i ω)⁻¹' A=headPass a L r:=by
    ext ω;simp only [A,Set.mem_preimage,Set.mem_iInter,Set.mem_Ici,headPass,Set.mem_ofPred_eq]
    constructor
    · intro h i hi;exact h ⟨i,hi⟩
    · intro h i;exact h i i.2
  have BQ:μ (prefixFloor (fun j=>a (L+j)) G)=μ (prefixFloor a G):=
    (iid_reindexed_law ind iid ma (k:=fun j=>L+j) (by intro i j e;exact Nat.add_left_cancel e)).measure_mem_eq (floorSet_measurable G)
  have HE:headPass a L r=⋂i∈range L,a i ⁻¹' Ici r:=by ext ω;simp [headPass]
  have HE':μ (headPass a L r)=(μ (a 0 ⁻¹' Ici r))^L:=by
    rw [HE,ind.meas_biInter (fun i _=> ⟨Ici r,measurableSet_Ici,rfl⟩)]
    calc
      _ = ∏_i∈range L,μ (a 0 ⁻¹' Ici r):=Finset.prod_congr rfl fun i _=>(iid i).measure_mem_eq (s:=Ici r) measurableSet_Ici
      _ = _:=by simp
  rw [E] at EQ
  change μ (headPass a L r ∩ prefixFloor (fun j=>a (L+j)) G)=μ (headPass a L r)*μ (prefixFloor (fun j=>a (L+j)) G) at EQ
  rw [EQ,BQ,HE']

theorem head_buffer {L G:ℕ} {u:ℕ → ℝ} {r:ℝ} (hr:0 < r) (fill:(G:ℝ) < L*r)
    (front:∀i,i < L → r ≤ u i) (tail:∀k,-(G:ℝ) ≤ pref (fun j=>u (L+j)) k):
    ∀k,0 < k → 0 < pref u k:=by
  have head(s:ℕ)(small:s ≤ L):s*r ≤ pref u s:=by
    have H:=sum_le_sum (s:=range s) (f:=fun _=>r) (g:=u) (fun i hi=>front i ((mem_range.mp hi).trans_le small))
    simpa [pref,nsmul_eq_mul] using H
  intro k hk;by_cases small:k ≤ L
  · exact (mul_pos (Nat.cast_pos.mpr hk) hr).trans_le (head k small)
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_ge small)
    rw [pref,sum_range_add]
    change 0 < pref u L + pref (fun j=>u (L+j)) j
    linarith only [fill,head L le_rfl,tail j]

theorem positive_drift_prefix (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) (integr:Integrable (a 0) μ) (mean:0 < μ[a 0]):
    0 < μ.real {ω| ∀n:ℕ,0 < pref (fun j=>a j ω) (n+1)} := by
  obtain ⟨r,hr,prob⟩:∃r:ℝ,0 < r ∧ 0 < μ (a 0 ⁻¹' Ici r):=by
    by_contra! h
    have null:∀n:ℕ,∀ᵐ ω ∂μ, a 0 ω  <  1/((n:ℝ)+1):=by
      intro n;apply ae_iff.mpr
      simp only [not_lt]
      exact nonpos_iff_eq_zero.mp (h (1/((n:ℝ)+1)) (by positivity))
    have z:∀ᵐ ω ∂μ,a 0 ω ≤ 0:=by
      filter_upwards [ae_all_iff.mpr null] with ω W
      by_contra! g;obtain ⟨n,hn⟩:=exists_nat_one_div_lt g;linarith only [W n,hn]
    exact (not_lt_of_ge (integral_nonpos_of_ae z)) mean
  obtain ⟨G,hG⟩:=((iid_drift_floor ind iid integr mean).eventually (lt_mem_nhds zero_lt_one)).exists
  obtain ⟨L,hL⟩:=exists_nat_gt ((G:ℝ)/r)
  have M:=headPass_floor_product ind iid ma L G r
  have p:0 < μ (headPass a L r ∩ prefixFloor (fun j=>a (L+j)) G):=by
    rw [M];exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ prob.ne') ((ENNReal.toReal_pos_iff.mp hG).1).ne')
  have mon:headPass a L r ∩ prefixFloor (fun j=>a (L+j)) G ⊆ {ω| ∀n:ℕ,0 < pref (fun j=>a j ω) (n+1)}:=by
    intro ω h n
    exact head_buffer hr ((div_lt_iff₀ hr).mp hL) h.1 h.2 (n+1) (Nat.succ_pos n)
  exact ENNReal.toReal_pos (ne_of_gt (p.trans_le (measure_mono mon))) (measure_ne_top _ _)

theorem positive_drift_unit (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) (integr:Integrable (a 0) μ) (mean:0 < μ[a 0]):
    0 < μ.real {ω| ∀n,∀x∈Icc (0:ℝ) 1,0 < (kac (n+1) (fun j=>a j ω)).eval x} := by
  apply (positive_drift_prefix ind iid ma integr mean).trans_le (measureReal_mono ?_)
  intro ω h n x hx
  exact positive_unit_of_prefix n _ (fun j _=>h j) x hx.1 hx.2

#print axioms iid_reindexed_law
#print axioms positive_drift_unit
end KiwiLean.R033
