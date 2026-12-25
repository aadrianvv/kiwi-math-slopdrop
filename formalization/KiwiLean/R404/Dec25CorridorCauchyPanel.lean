import KiwiLean.R404.Dec25CorridorMovingRoom

/-! A recursive split need not assign any continuum object to its
unpunctured cluster or any conditional distribution. Each fixed finite
Boolean program is Cauchy on the *original common coupling*. Number of
seams and the program may vary with the error. This gives a criterion
applicable inductively to children, with no accumulation of uncountably
many port parameters. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Classical Topology BigOperators

def eventCauchy {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(E:ℕ→Set Ω):Prop:=
  ∀ ε:ℝ,0<ε→∀ᶠ p:ℕ×ℕ in atTop, μ.real (errors (E p.1) (E p.2))≤ε

private theorem left_large : Tendsto (Prod.fst:ℕ×ℕ→ℕ) atTop atTop:=
  tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.1⟩
private theorem right_large : Tendsto (Prod.snd:ℕ×ℕ→ℕ) atTop atTop:=
  tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.2⟩

private theorem swap_errors {Ω:Type*}(A B:Set Ω):errors A B=errors B A:=union_comm ..

theorem eventCauchy_of_read_limit {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (E:ℕ→Set Ω)(U:Set Ω)(one:Tendsto (fun n=>μ.real (errors (E n) U)) atTop (𝓝 0)):
    eventCauchy μ E:=by
  intro ε pos
  have sm:=one.eventually_lt_const (show 0<ε/2 by linarith)
  filter_upwards [left_large.eventually sm,right_large.eventually sm] with p l r
  have h:=errors_triangle μ (E p.1) U (E p.2)
  rw [swap_errors U (E p.2)] at h
  linarith only [l,r,h]

theorem eventCauchy_formula {Ω I:Type*}[MeasurableSpace Ω][Fintype I](μ:Measure Ω)[IsFiniteMeasure μ]
    (E:I→ℕ→Set Ω)(good:∀i,eventCauchy μ (E i))(accept:(I→Bool)→Prop):
    eventCauchy μ (fun n=>{x|accept (fun i=>decide (x∈E i n))}) :=by
  intro ε pos
  let c:ℝ:=Fintype.card I
  have nn:0≤c:=Nat.cast_nonneg _
  have small:0<ε/(c+1):=by positivity
  filter_upwards [Filter.eventually_all.mpr (fun i=>good i _ small)] with p good
  have pay: μ.real (errors {x|accept (fun i=>decide (x∈E i p.1))} {x|accept (fun i=>decide (x∈E i p.2))})
       ≤ ∑i,μ.real (errors (E i p.1) (E i p.2)):=by
    apply (measureReal_mono (s₂:=⋃i,errors (E i p.1) (E i p.2)) ?_).trans (measureReal_iUnion_fintype_le _)
    intro x h
    by_contra absent
    have eq: (fun i=>decide (x∈E i p.1))=(fun i=>decide (x∈E i p.2)):=by
      funext i
      have agree:x∉errors (E i p.1) (E i p.2):=fun hi=>absent (mem_iUnion.mpr ⟨i,hi⟩)
      simp only [errors,mem_union,Set.mem_sdiff] at agree
      apply Bool.decide_congr
      tauto
    change (accept (fun i=>decide (x∈E i p.1)) ∧ ¬accept (fun i=>decide (x∈E i p.2))) ∨
      (accept (fun i=>decide (x∈E i p.2)) ∧ ¬accept (fun i=>decide (x∈E i p.1))) at h
    rw [eq] at h
    tauto
  apply pay.trans
  calc _ ≤ ∑ _i:I, ε/(c+1) := Finset.sum_le_sum (fun i _=>good i)
       _ = c*(ε/(c+1)) :=by simp [c]
       _ ≤ (c+1)*(ε/(c+1)) := mul_le_mul_of_nonneg_right (by linarith) small.le
       _ = ε := by field_simp [show c+1≠0 by linarith]

theorem eventCauchy_approx {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (A:ℕ→Set Ω)
    (approx:∀ ε:ℝ,0<ε→∃T:ℕ→Set Ω,eventCauchy μ T ∧ ∀ᶠ n in atTop,μ.real (errors (A n) (T n))≤ε):
    eventCauchy μ A:=by
  intro ε pos
  obtain ⟨T,good,both⟩:=approx (ε/3) (by linarith)
  filter_upwards [left_large.eventually both,right_large.eventually both,good (ε/3) (by linarith)] with p le ri mid
  have a:=errors_triangle μ (A p.1) (T p.1) (A p.2)
  have b:=errors_triangle μ (T p.1) (T p.2) (A p.2)
  rw [swap_errors (T p.2) (A p.2)] at b
  linarith only [le,ri,mid,a,b]

#print axioms eventCauchy_of_read_limit
#print axioms eventCauchy_formula
#print axioms eventCauchy_approx
end KiwiLean.R404.GPSRoom
end

