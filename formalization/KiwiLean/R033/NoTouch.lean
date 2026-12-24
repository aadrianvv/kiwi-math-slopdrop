import KiwiLean.R033.BorelRoots
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
/-! An all-real-line weak-sign test is as good as strong sign almost surely
whenever the independent constant coefficient has no atoms. For each fixed
tail, at most one vertical shift can both touch zero and stay nonpositive.
There is no discriminant convention and no assumption on a leading degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal
def nonposCone (d:ℕ):Set (ℕ→ℝ):={u|∀x,(kac d u).eval x≤0}
def touchCone (d:ℕ):Set (ℕ→ℝ):= nonposCone d \ {u|Avoid (kac d u)}

theorem nonposCone_closed (d:ℕ):IsClosed (nonposCone d):=by
  have E:nonposCone d=⋂ x:ℝ,{u:ℕ→ℝ|(kac d u).eval x≤0}:=by ext u;simp [nonposCone]
  rw [E]
  apply isClosed_iInter;intro x
  apply isClosed_le _ continuous_const
  simp_rw [kac_eval]
  fun_prop

theorem touchCone_borel (d:ℕ):MeasurableSet (touchCone d):=
  (nonposCone_closed d).measurableSet.diff (avoid_borel d)

def withHead (z:(ℕ→ℝ)×ℝ) : ℕ→ℝ
  | 0=>z.2
  | n+1=>z.1 n

theorem withHead_measurable : Measurable withHead := by
  apply Measurable.of_eval;intro i;cases i with
  | zero=>exact measurable_snd
  | succ n=>exact (measurable_pi_apply n).comp measurable_fst

theorem head_eval (n:ℕ) (u:ℕ→ℝ) (c x:ℝ):
    (kac (n+1) (withHead (u,c))).eval x =
    (∑j∈range n,u j*x^(j+1))+c := by
  rw [kac_eval,sum_range_succ'];simp [withHead]

theorem touch_slice (n:ℕ) (u:ℕ→ℝ):
    (Prod.mk u ⁻¹' (withHead ⁻¹' touchCone (n+1))).Subsingleton := by
  intro c hc d hd
  change (∀x,(kac (n+1) (withHead (u,c))).eval x≤0) ∧ ¬Avoid (kac (n+1) (withHead (u,c))) at hc
  change (∀x,(kac (n+1) (withHead (u,d))).eval x≤0) ∧ ¬Avoid (kac (n+1) (withHead (u,d))) at hd
  obtain ⟨ac,hc⟩:=hc;obtain ⟨ad,hd⟩:=hd
  unfold Avoid at hc hd
  push Not at hc hd
  obtain ⟨x,hx⟩:=hc;obtain ⟨y,hy⟩:=hd
  have p:=ac y;have q:=ad x
  simp only [head_eval] at p q hx hy
  linarith

variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}

omit [IsProbabilityMeasure μ] in
theorem tail_head_independent (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) :
    IndepFun (fun ω j=>a (j+1) ω) (a 0) μ := by
  let A : Set ℕ := Set.Ioi 0
  let B:Set ℕ:={0}
  have dis:Disjoint A B:=by
    apply Set.disjoint_left.mpr
    intro x h b
    change 0<x at h;change x=0 at b;omega
  let φ:(A→ℝ)→(ℕ→ℝ):=fun v j=>v ⟨j+1,Nat.succ_pos j⟩
  let ψ:(B→ℝ)→ℝ:=fun v=>v ⟨0,rfl⟩
  exact (ind.indepFun_set A B dis ma).comp (φ:=φ) (ψ:=ψ)
    (Measurable.of_eval (fun j=>measurable_pi_apply (⟨j+1,Nat.succ_pos j⟩:A)))
    (measurable_pi_apply (⟨0,rfl⟩:B))

theorem global_touch_null (n:ℕ) (ind:iIndepFun a μ) (ma:∀j,Measurable (a j))
    [NullSingletonClass (μ.map (a 0))] :
    μ {ω|(fun j=>a j ω)∈touchCone (n+1)}=0 := by
  let t:Ω→ℕ→ℝ:=fun ω j=>a (j+1) ω
  let Z:Ω→(ℕ→ℝ)×ℝ:=fun ω=>(t ω,a 0 ω)
  let Bad:=withHead ⁻¹' touchCone (n+1)
  have mb:MeasurableSet Bad:=withHead_measurable (touchCone_borel _)
  have mt:Measurable t:=Measurable.of_eval (fun j=>ma (j+1))
  have mz:Measurable Z:=mt.prodMk (ma 0)
  have prod:μ.map Z = (μ.map t).prod (μ.map (a 0)):=
    (tail_head_independent ind ma).map_prod_eq_prod_map_map mt.aemeasurable (ma 0).aemeasurable
  have zero:∀u,(μ.map (a 0)) (Prod.mk u ⁻¹' Bad)=0:=fun u=>(touch_slice n u).measure_zero _
  have P:(μ.map Z) Bad=0:=by
    rw [prod,Measure.prod_apply mb]
    simp_rw [zero];simp
  rw [Measure.map_apply mz mb] at P
  have eq:∀ω,withHead (Z ω)=fun j=>a j ω:=by intro ω;funext i;cases i<;>rfl
  change μ {ω|withHead (Z ω)∈touchCone (n+1)}=0 at P
  simpa only [eq] using P

theorem weak_nonpositive_le_root_avoidance (n:ℕ) (ind:iIndepFun a μ) (ma:∀j,Measurable (a j))
    [NullSingletonClass (μ.map (a 0))] :
    μ.real {ω|∀x,(kac (n+1) (fun j=>a j ω)).eval x≤0} ≤
      μ.real {ω|Avoid (kac (n+1) (fun j=>a j ω))} := by
  let B:Set Ω:={ω|(fun j=>a j ω)∈touchCone (n+1)}
  let A:Set Ω:={ω|Avoid (kac (n+1) (fun j=>a j ω))}
  have h:B∪A ⊇ {ω|∀x,(kac (n+1) (fun j=>a j ω)).eval x≤0}:= by
    intro ω hw;by_cases v:ω∈A
    · exact Or.inr v
    · exact Or.inl ⟨hw,v⟩
  have Z:μ.real B=0:=by rw [measureReal_def,global_touch_null n ind ma,ENNReal.toReal_zero]
  have F:=(measureReal_mono (μ:=μ) h).trans (measureReal_union_le B A)
  simpa only [Z,zero_add] using F

#print axioms global_touch_null
#print axioms weak_nonpositive_le_root_avoidance
end KiwiLean.R033
