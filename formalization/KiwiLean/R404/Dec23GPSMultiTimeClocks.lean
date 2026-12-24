import KiwiLean.R404.Dec23GPSEmpiricalClock

/-! Exact joint law at *all* finitely many requested times, deduced from
heterogeneous thresholds by the finite zero-mask theorem. A single uniform
clock per retained site is used at every time. Poisson arrivals at the same
site are collapsed to their first arrival rather than declared independent.
This is valid at zero rate and with arbitrary coincidences among test times. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {I J:Type*} [Fintype I] [Fintype J]
variable {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def oneAt (F:Ω→I→Bias→Bool) (a:I→Bias) (w:Ω) (i:I):Bool:=F w i (a i)
def allAt (F:Ω→I→Bias→Bool) (t:J→Bias) (w:Ω) (ij:I×J):Bool:=F w ij.1 (t ij.2)

private theorem flags_meas {L:Type*} {g:Ω→L→Bool} (hm:∀i,Measurable (fun w=>g w i)):Measurable g:=
  Measurable.of_eval hm

omit [Fintype I] [MeasurableSpace Ω] in
private theorem collapse_mask (F:Ω→I→Bias→Bool) (mono:∀w i t u,t≤u→ F w i t=true→F w i u=true)
    (t:J→Bias) (P:Finset (I×J)) :
    let js:=fun i:I=>Finset.univ.filter (fun j:J=>(i,j)∈P)
    let top:=fun i:I=>(js i).sup t
    let used:=P.image Prod.fst
    allAt F t ⁻¹' zeros P = oneAt F top ⁻¹' zeros used := by
  intro js top used
  ext w
  change (∀ij∈P,F w ij.1 (t ij.2)=false) ↔ (∀i∈used,F w i (top i)=false)
  have mem (i:I) (j:J) : j∈js i ↔ (i,j)∈P := by simp [js]
  constructor
  · intro h i hi
    obtain ⟨⟨k,j⟩,hp,eq⟩:=Finset.mem_image.mp hi
    change k=i at eq;subst k
    have non:(js i).Nonempty:=⟨j,(mem i j).mpr hp⟩
    obtain ⟨j',hj,upper⟩:=(js i).exists_mem_eq_sup non t
    change F w i ((js i).sup t)=false
    rw [upper];exact h (i,j') ((mem _ _).mp hj)
  · intro h ij hp
    have hi:ij.1∈used:=Finset.mem_image_of_mem Prod.fst hp
    have ht:t ij.2≤top ij.1:=Finset.le_sup (f:=t) ((mem _ _).mpr hp)
    cases e:F w ij.1 (t ij.2) with
    | false=>rfl
    | true=>exact Bool.noConfusion ((mono w ij.1 _ _ ht e).symm.trans (h _ hi))

theorem all_laws_of_heterogeneous (μ:Measure Ω) (ν:Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F:Ω→I→Bias→Bool) (G:Ξ→I→Bias→Bool)
    (fm:∀i t,Measurable (fun w=>F w i t)) (gm:∀i t,Measurable (fun w=>G w i t))
    (fi:∀w i t u,t≤u→ F w i t=true→F w i u=true) (gi:∀w i t u,t≤u→ G w i t=true→G w i u=true)
    (single:∀a:I→Bias,μ.map (oneAt F a)=ν.map (oneAt G a)) (t:J→Bias):
    μ.map (allAt F t)=ν.map (allAt G t) :=by
  apply finite_void_ext
  intro P
  let js:=fun i:I=>Finset.univ.filter (fun j:J=>(i,j)∈P)
  let a:=fun i:I=>(js i).sup t
  let used:=P.image Prod.fst
  have E:=(congrArg (fun m:Measure (I→Bool)=>m.real (zeros used)) (single a))
  have fm1:Measurable (oneAt F a):=Measurable.of_eval (fun i=>fm i (a i))
  have gm1:Measurable (oneAt G a):=Measurable.of_eval (fun i=>gm i (a i))
  have fma:Measurable (allAt F t):=Measurable.of_eval (fun ij=>fm ij.1 (t ij.2))
  have gma:Measurable (allAt G t):=Measurable.of_eval (fun ij=>gm ij.1 (t ij.2))
  have ma:MeasurableSet (zeros P):=(Set.to_countable _).measurableSet
  have mb:MeasurableSet (zeros used):=(Set.to_countable _).measurableSet
  change (μ.map (oneAt F a)).real (zeros used)=(ν.map (oneAt G a)).real (zeros used) at E
  rw [map_measureReal_apply (μ:=μ) fm1 mb,map_measureReal_apply (μ:=ν) gm1 mb] at E
  rw [map_measureReal_apply (μ:=μ) fma ma,map_measureReal_apply (μ:=ν) gma ma,
    collapse_mask F fi t P,collapse_mask G gi t P]
  exact E

variable {Z:Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z]
def arrived (z:I→Z) (c:Cloud (Z×Bias)) (i:I) (t:Bias):Bool:=limitFlag z (fun _=>t) c i
def turned (a:ℝ≥0) (u:I→Bias) (i:I) (t:Bias):Bool:=realFlag a (fun _=>t) u i

/-- Conditional on the actual finite set of retained sites, and without any
approximation, one timestamped Poisson cloud gives the entire finite joint
exponential switch process when one retains the earliest mark at each site. -/
theorem first_arrival_law (a:ℝ≥0) {z:I→Z} (inject:Injective z) (t:J→Bias):
    (actualCloud (timed (spatial a z))).map (allAt (arrived z) t)=
      (Measure.pi (fun _:I=>(volume:Measure Bias))).map (allAt (turned a) t) :=by
  apply all_laws_of_heterogeneous
  · intro i u
    exact (measurable_pi_apply i).comp (occupancy_meas (siteCell z (fun _=>u)) (siteCell_meas z _))
  · intro i u;exact (measurable_threshold _).comp (measurable_pi_apply i)
  · intro c i s u le yes
    have h: c∉avoids (siteCell z (fun _=>s) i):=by
      intro bad;exact Bool.false_ne_true (by simpa only [arrived,limitFlag,occupancy,ite_eq_left bad] using yes)
    have no:c∉avoids (siteCell z (fun _=>u) i):=fun absent=>h fun k hk hit=>absent k hk ⟨hit.1,hit.2.trans le⟩
    exact ite_eq_right no
  · intro w i s u le h
    change threshold _ _=true at h ⊢
    simp only [threshold,decide_eq_true_eq] at h ⊢
    apply h.trans
    change 1-Real.exp (-((a:ℝ)*(s:ℝ)))≤1-Real.exp (-((a:ℝ)*(u:ℝ)))
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left le a.property))) 1
  · exact heterogeneous_flags a inject

#print axioms first_arrival_law
end KiwiLean.R404.GPSPoisson
