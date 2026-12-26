import KiwiLean.S0003.CompactPenaltyLimit
import KiwiLean.S0003.ShiftedEnergySublevel
/-! Genuine finite-potential shifted minimizers, and their strong
infinite-penalty limit under compact energy sublevels. All minimizations range
over the original unbounded closed epigraph. Only the zero-penalty minimizer
is to be identified by the original quadratic form. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H]

def shiftedObjective (f:H) (w:H×ℝ) : ℝ := w.2+‖w.1-f‖^2

theorem finite_shifted_penalty_minimum (G:Set (H×ℝ)) (cl:IsClosed G)
    (nn:∀(u:H)(s:ℝ),(u,s)∈G→0≤s) (z : ((0:H),(0:ℝ))∈G)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈G}))
    (P:H→ℝ) (cp:Continuous P) (pn:∀u,0≤P u) (p0:P 0=0) (f:H) (n:ℕ) :
    ∃w∈G,∀v∈G,shiftedObjective f w+(n:ℝ)*P w.1 ≤ shiftedObjective f v+(n:ℝ)*P v.1 := by
  let a:=‖f‖^2
  let S:=G ∩ {v|shiftedObjective f v≤a}
  have SC : IsCompact S := shifted_subgraph_compact G G (Subset.rfl) cl nn comp f
  have zo : ((0:H),(0:ℝ))∈S := ⟨z,by simp [shiftedObjective,a]⟩
  let J:H×ℝ→ℝ := fun v=>shiftedObjective f v+(n:ℝ)*P v.1
  have cj : Continuous J := (continuous_snd.add ((continuous_fst.sub continuous_const).norm.pow 2)).add
    (continuous_const.mul (cp.comp continuous_fst))
  obtain ⟨w,ws,low⟩:=SC.exists_isMinOn ⟨_,zo⟩ cj.continuousOn
  have bud : J w≤a := by simpa [J,shiftedObjective,a,p0] using low zo
  refine ⟨w,ws.1,?_⟩
  intro v vg
  by_cases q:shiftedObjective f v≤a
  · exact low (show v∈S from ⟨vg,q⟩)
  · exact bud.trans ((le_of_not_ge q).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pn v.1))))

theorem original_shifted_penalty_converges (G:Set (H×ℝ)) (cl:IsClosed G)
    (nn:∀(u:H)(s:ℝ),(u,s)∈G→0≤s) (z : ((0:H),(0:ℝ))∈G)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈G}))
    (P:H→ℝ) (cp:Continuous P) (pn:∀u,0≤P u) (p0:P 0=0) (f y:H)
    (unique:∀w∈G,P w.1=0→(∀v∈G,P v.1=0→shiftedObjective f w≤shiftedObjective f v)→w.1=y)
    (x:ℕ→H×ℝ) (xg:∀n,x n∈G)
    (low:∀(n:ℕ) v,v∈G→shiftedObjective f (x n)+(n:ℝ)*P (x n).1 ≤
        shiftedObjective f v+(n:ℝ)*P v.1) :
    Tendsto (fun n=>(x n).1) atTop (𝓝 y) := by
  let a:=‖f‖^2
  let S:=G ∩ {v|shiftedObjective f v≤a}
  have SC : IsCompact S := shifted_subgraph_compact G G (Subset.rfl) cl nn comp f
  have bd (n:ℕ) : shiftedObjective f (x n)+(n:ℝ)*P (x n).1≤a := by
    simpa [a,shiftedObjective,p0] using low n ((0:H),0) z
  have xp (n:ℕ) : 0≤(n:ℝ)*P (x n).1 := mul_nonneg (Nat.cast_nonneg _) (pn _)
  have xc (n:ℕ) : x n∈S := ⟨xg n,(le_add_of_nonneg_right (xp n)).trans (bd n)⟩
  refine compact_finite_penalty_limit S SC (shiftedObjective f) (fun v=>P v.1)
    (continuous_snd.add ((continuous_fst.sub continuous_const).norm.pow 2)) (cp.comp continuous_fst)
    (fun v _=>pn v.1) x xc a ?_ ?_ Prod.fst continuous_fst y ?_
  · intro n
    exact (le_add_of_nonneg_left (add_nonneg (nn _ _ (xg n)) (sq_nonneg _))).trans (bd n)
  · intro n v vs pv
    exact (le_add_of_nonneg_right (xp n)).trans (by simpa only [pv,mul_zero,add_zero] using low n v vs.1)
  · intro w ws pw minS
    apply unique w ws.1 pw
    intro v vg pv
    by_cases q:shiftedObjective f v≤a
    · exact minS v ⟨vg,q⟩ pv
    · exact ws.2.trans (le_of_not_ge q)

#print axioms finite_shifted_penalty_minimum
#print axioms original_shifted_penalty_converges
end KiwiLean.S0003

