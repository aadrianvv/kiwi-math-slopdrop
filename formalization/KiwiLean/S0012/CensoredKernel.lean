import KiwiLean.S0012.TerminalMass
import KiwiLean.S0012.StarBinomial
import KiwiLean.S0012.Branching

/-! The exact subprobability kernel which advances one genuinely fresh
censored stage. Conditioning the starting root to have the prescribed
marker degree does not alter its iid child forest. Every selected terminal
has the prescribed next degree and its *entire* forest law factors. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def starRoot (k : ℕ) (X : ℕ→Tree) : Tree
  | [] => k
  | i::w => X i w

theorem measurable_starRoot (k : ℕ) : Measurable (starRoot k) := by
  apply measurable_pi_iff.mpr; intro v
  cases v with
  | nil => exact measurable_const
  | cons i w => exact (measurable_pi_apply w).comp (measurable_pi_apply i)

@[simp] theorem starRoot_forest (T : Tree) (v : Address) : starRoot (T v) (forest v T)=below T v := by
  funext w
  cases w with
  | nil => simp [starRoot,below]
  | cons i w => simp [starRoot,forest,below]

@[simp] theorem forest_starRoot (k : ℕ) (X : ℕ→Tree) : forest [] (starRoot k X)=X := by rfl

def atStar (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) (f : Tree→ℝ≥0∞) :=
  ∫⁻ X, f (starRoot k X) ∂Measure.infinitePi (fun _ : ℕ=>gw ν)

theorem star_condition (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) {f : Tree→ℝ≥0∞} (hf : Measurable f)
    (h : ∀ T : Tree,T []≠k → f T=0) :
    (∫⁻ T,f T ∂gw ν)=ν {k}*atStar ν k f := by
  let G (j : ℕ) (X : ℕ→Tree) := if j=k then f (starRoot j X) else 0
  have hm (j : ℕ) : Measurable (G j) := by
    by_cases hj : j=k
    · subst j
      simp only [G,ite_true]
      exact hf.comp (measurable_starRoot k)
    · simp only [G,hj,ite_false];exact measurable_const
  have he (T : Tree) : G (T []) (forest [] T)=f T := by
    by_cases hj : T []=k
    · simp only [G,ite_eq_left hj,starRoot_forest,below_nil]
    · simp only [G,ite_eq_right hj,h T hj]
  conv_lhs => rw [←show (fun T => G (T []) (forest [] T))=f from funext he]
  rw [offspring_and_forest ν G hm]
  rw [tsum_eq_single k]
  · simp [G,atStar]
  · intro j hj; simp [G,hj]

namespace Schedule
variable (s : Schedule)

def censoredCandidates (n : ℕ) (T : Tree) : Finset ℕ :=
  starChildren {U : Tree | s.eligible (fun Y=>s.CensoredOK Y (n+1)) (n+1) U} (s.marker n) (forest [] T)

theorem measurable_censoredCandidates (n : ℕ) : Measurable (s.censoredCandidates n) :=
  (measurable_starChildren (s.measurableSet_eligible (s.measurableSet_censoredOK _) _) _).comp (measurable_forest [])

def stageOK (J : ℕ→ℕ) (n : ℕ) (T : Tree) : Prop :=
  T []=s.marker n ∧ J n ≤ (s.censoredCandidates n T).card

theorem measurableSet_stageOK (J : ℕ→ℕ) (n : ℕ) : MeasurableSet {T : Tree | s.stageOK J n T} :=
  (measurableSet_eq_fun (measurable_pi_apply []) measurable_const).inter
    (measurableSet_le measurable_const ((Measurable.of_discrete (f:=Finset.card)).comp (s.measurable_censoredCandidates n)))

def stageKernel (J : ℕ→ℕ) (n : ℕ) : Address→Tree→ℝ≥0∞
  | [],_ => 0
  | i::w,T => if s.stageOK J n T then ENNReal.ofReal (unifSplit (s.censoredCandidates n T) i)*
      s.terminalWeight (n+1) w (below T [i]) else 0

theorem measurable_stageKernel (J : ℕ→ℕ) (n : ℕ) (v : Address) : Measurable (s.stageKernel J n v) := by
  cases v with
  | nil => exact measurable_const
  | cons i w =>
    exact (((Measurable.of_discrete (f:=fun A : Finset ℕ=>ENNReal.ofReal (unifSplit A i))).comp (s.measurable_censoredCandidates n)).mul
      ((s.measurable_terminalWeight (n+1) w).comp (measurable_below [i]))).ite (s.measurableSet_stageOK J n) measurable_const

theorem stage_other_root (J : ℕ→ℕ) (n : ℕ) (v : Address) {T : Tree} (h : T []≠s.marker n) :
    s.stageKernel J n v T=0 := by cases v <;> simp [stageKernel,stageOK,h]

theorem stage_other_end (J : ℕ→ℕ) (n : ℕ) (v : Address) {T : Tree} (h : T v≠s.marker (n+1)) :
    s.stageKernel J n v T=0 := by
  cases v with
  | nil => rfl
  | cons i w =>
    have hh : below T [i] w≠s.marker (n+1) := h
    simp [stageKernel,s.terminalWeight_off_marker (n+1) w _ hh]

theorem stageKernel_mass (J : ℕ→ℕ) (n : ℕ) (hn : 0<J n) (T : Tree) :
    (∑' v : Address,s.stageKernel J n v T)=if s.stageOK J n T then 1 else 0 := by
  rw [tsum_address_by_head]
  by_cases h : s.stageOK J n T
  · let A:=s.censoredCandidates n T
    have hA : A.Nonempty := Finset.card_pos.mp (hn.trans_le h.2)
    simp only [stageKernel,h,ite_true,zero_add]
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_eq_sum (s:=A)]
    · calc
        _ = ∑ i∈A,ENNReal.ofReal (unifSplit A i) := by
          apply Finset.sum_congr rfl;intro i hi
          have he : s.eligible (fun Y=>s.CensoredOK Y (n+1)) (n+1) (below T [i]) :=
            (Finset.mem_filter.mp (show i∈s.censoredCandidates n T from hi)).2
          rw [s.terminalWeight_mass (n+1) he,mul_one]
        _ = _ := by
          rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>unifSplit_nonneg A i),sum_unifSplit A A (by rfl) hA,ENNReal.ofReal_one]
    · intro i hi;change ENNReal.ofReal (unifSplit A i)*_=0;simp [unifSplit,hi]
  · simp [stageKernel,h]

theorem stageKernel_reads_only (J : ℕ→ℕ) (n : ℕ) (v : Address)
    (hd : s.cap (n+1)<s.marker (n+1)) (hc : ∀ j,n+1<j→j<s.far (n+1)→s.cap j<s.marker (n+1)) :
    Measurable[coords (strictDesc v)ᶜ] (s.stageKernel J n v) := by
  apply measurable_of_reads_only (s.measurable_stageKernel J n v)
  intro T U h
  have hend:=h (root_not_strictDesc v)
  by_cases ht : T v=s.marker (n+1)
  · cases v with
    | nil => rfl
    | cons i w =>
      have hroot : T []=U [] := by apply h;rintro ⟨j,u,hu⟩;simp at hu
      have hsub : EqOn (below T [i]) (below U [i]) (strictDesc w)ᶜ := by
        intro z hz; apply h; rintro ⟨j,u,hu⟩;exact hz ⟨j,u,(List.cons.inj hu).2⟩
      have hstop := terminal_changes_invisible _ w (below T [i]) (below U [i]) hsub ht
      have he : s.censoredCandidates n T=s.censoredCandidates n U := by
        ext j; simp only [censoredCandidates,starChildren,Finset.mem_filter]
        by_cases hij : i=j
        · subst j
          simp only [Set.mem_ofPred_eq,eligible,forest,List.nil_append,s.censoredRoute_states hd hc hstop]
        · have hs : forest [] T j=forest [] U j := by
            funext z;apply h;rintro ⟨a,u,hu⟩;exact hij (List.cons.inj hu).1.symm
          rw [hs]
      simp only [stageKernel,stageOK,hroot,he,s.terminalWeight_states hd hc w hstop]
      by_cases hh : U []=s.marker n ∧ J n≤(s.censoredCandidates n U).card <;> simp [hh]
  · rw [s.stage_other_end J n v ht,s.stage_other_end J n v (hend ▸ ht)]

theorem stageKernel_fresh (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ→ℕ) (n : ℕ)
    (hν : ν {s.marker n}≠0) (hd : s.cap (n+1)<s.marker (n+1)) (hc : ∀ j,n+1<j→j<s.far (n+1)→s.cap j<s.marker (n+1))
    {f : Tree→ℝ≥0∞} (hf : Measurable f) :
    atStar ν (s.marker n) (fun T=>∑' v,s.stageKernel J n v T*f (below T v)) =
    atStar ν (s.marker n) (fun T=>∑' v,s.stageKernel J n v T)*atStar ν (s.marker (n+1)) f := by
  let F:=fun X : ℕ→Tree=> f (starRoot (s.marker (n+1)) X)
  have he (T : Tree) (v : Address) : s.stageKernel J n v T*F (forest v T)=s.stageKernel J n v T*f (below T v) := by
    by_cases h : T v=s.marker (n+1)
    · simp [F,←h]
    · rw [s.stage_other_end J n v h,zero_mul,zero_mul]
  have H := weighted_stopping_forest ν (f:=F) (fun v=>s.stageKernel_reads_only J n v hd hc) (hf.comp (measurable_starRoot (s.marker (n+1))))
  change (∫⁻T,∑' v,s.stageKernel J n v T*F (forest v T) ∂gw ν)=_ at H
  simp_rw [he] at H
  have h1m : Measurable (fun T=>∑' v:Address,s.stageKernel J n v T*f (below T v)) :=
    Measurable.tsum (fun v:Address=>(s.measurable_stageKernel J n v).mul (hf.comp (measurable_below v)))
  have h2m : Measurable (fun T=>∑' v:Address,s.stageKernel J n v T) := Measurable.tsum (s.measurable_stageKernel J n)
  have h1:=star_condition ν (s.marker n) h1m (fun T h=>by simp [fun v:Address=>s.stage_other_root J n v h])
  have h2:=star_condition ν (s.marker n) h2m (fun T h=>by simp [fun v:Address=>s.stage_other_root J n v h])
  rw [h1,h2,mul_assoc] at H
  exact (ENNReal.mul_right_inj hν (measure_ne_top ν _)).mp H

#print axioms stageKernel_mass
#print axioms stageKernel_fresh
end Schedule
end
end KiwiLean.S0012
