import KiwiLean.R033.EndpointCapCLT

/-! Joint survival at both physical Kac edges comes from independent parity
sums, not from a false independence of the positive/negative charts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

def standardizedSum (d:ℕ) (u:ℕ→ℝ):ℝ := (sqrt d)⁻¹ * (∑j∈range d,u j)
def normalMass (s:Set ℝ):ℝ := (gaussianReal 0 1).real s

theorem iid_standardized_window (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (M:μ[a 0]=0) (V:Var[a 0;μ]=1) {s:Set ℝ} (ms:MeasurableSet s)
    (bd:(gaussianReal 0 1) (frontier s)=0):
    Tendsto (fun n:ℕ=>μ.real {ω|standardizedSum n (fun j=>a j ω)∈s}) atTop (𝓝 (normalMass s)) := by
  let N:=gaussianReal 0 1
  let Z (n:ℕ) (ω:Ω):ℝ:=standardizedSum n (fun j=>a j ω)
  have E:μ[a 0 ^ 2]=1:=by
    rw [←V,variance_of_integral_eq_zero (iid 0).aemeasurable_fst M]
    rfl
  have C:=tendstoInDistribution_inv_sqrt_mul_sum (Y:=id) (P':=N) HasLaw.id M E ind iid
  have B:(N.map id) (frontier s)=0:=by simpa only [Measure.map_id] using bd
  have T:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' C.tendsto B
  change Tendsto (fun n=>μ.map (Z n) s) atTop (𝓝 ((N.map id) s)) at T
  rw [Measure.map_id] at T
  have T':Tendsto (fun n:ℕ=>(μ.map (Z n)).real s) atTop (𝓝 (normalMass s)):=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp T
  apply T'.congr'
  filter_upwards with n
  exact map_measureReal_apply_of_aemeasurable (C.forall_aemeasurable n) ms

def evenIndex (j:ℕ):ℕ:=2*j
def oddIndex (j:ℕ):ℕ:=2*j+1
def parSum (k:ℕ→ℕ) (d:ℕ) (ω:Ω) (a:ℕ→Ω→ℝ):ℝ :=
  standardizedSum d (fun i=>a (k i) ω)

omit [IsProbabilityMeasure μ] in
theorem parity_independent (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (m n:ℕ):
    IndepFun (fun ω=>parSum evenIndex m ω a) (fun ω=>parSum oddIndex n ω a) μ := by
  let A:Set ℕ:=Set.range evenIndex
  let B:Set ℕ:=Set.range oddIndex
  have dis:Disjoint A B:=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    simp only [evenIndex,oddIndex] at h
    omega
  let φ:(A→ℝ)→ℝ:=fun x=>standardizedSum m (fun i=>x ⟨evenIndex i,⟨i,rfl⟩⟩)
  let ψ:(B→ℝ)→ℝ:=fun x=>standardizedSum n (fun i=>x ⟨oddIndex i,⟨i,rfl⟩⟩)
  apply (ind.indepFun_set A B dis ma).comp (φ:=φ) (ψ:=ψ)
  · dsimp [φ,standardizedSum];fun_prop
  · dsimp [ψ,standardizedSum];fun_prop

def evenPass:Set ℝ:=Ioi 2
def oddPass:Set ℝ:=Ioo (-(1/2)) (1/2)
def parityMass:ℝ:=normalMass evenPass * normalMass oddPass

theorem parityMass_pos : 0<parityMass := by
  apply mul_pos
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have B:volume evenPass=0:=gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal)≠0) h
    simp [evenPass] at B
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have B:volume oddPass=0:=gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal)≠0) h
    norm_num [oddPass,Real.volume_Ioo] at B

theorem parity_screen_limit (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀j,Measurable (a j)) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1):
    Tendsto (fun m:ℕ=>μ.real {ω|parSum evenIndex (m+1) ω a∈evenPass ∧ parSum oddIndex m ω a∈oddPass})
      atTop (𝓝 parityMass) := by
  let : NullSingletonClass (gaussianReal 0 1):=nullSingletonClass_gaussianReal (by norm_num)
  have ie:Function.Injective evenIndex:=by intro i j h;unfold evenIndex at h;omega
  have io:Function.Injective oddIndex:=by intro i j h;unfold oddIndex at h;omega
  have S (k:ℕ→ℕ) (hk:Function.Injective k) (s:Set ℝ) (ms:MeasurableSet s)
      (b:(gaussianReal 0 1) (frontier s)=0):
      Tendsto (fun n=>μ.real {ω|parSum k n ω a∈s}) atTop (𝓝 (normalMass s)) :=
    iid_standardized_window (a:=fun j=>a (k j)) (ind.precomp hk)
      (fun j=>(iid (k j)).trans (iid (k 0)).symm) (M _) (V _) ms b
  have Te:=S evenIndex ie evenPass measurableSet_Ioi (by change (gaussianReal 0 1) (frontier (Ioi (2:ℝ)))=0; simp)
  have To:=S oddIndex io oddPass measurableSet_Ioo (by
    change (gaussianReal 0 1) (frontier (Ioo (-(1/2):ℝ) (1/2)))=0
    rw [frontier_Ioo (by norm_num)]
    exact ((Set.finite_singleton _).insert _).measure_zero _)
  have T:=(Te.comp (tendsto_add_atTop_nat 1)).mul To
  apply T.congr'
  filter_upwards with m
  have h:=(parity_independent ind ma (m+1) m).measure_inter_preimage_eq_mul _ _
    (show MeasurableSet evenPass from measurableSet_Ioi)
    (show MeasurableSet oddPass from measurableSet_Ioo)
  exact ENNReal.toReal_mul.symm.trans (congrArg ENNReal.toReal h).symm

#print axioms parity_screen_limit
end KiwiLean.R033
