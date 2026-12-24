import KiwiLean.R033.GaussianTransforms
import KiwiLean.R033.PositiveDriftUnit
/-! Genuine independence and exact equal laws of the two opposite bulk
middles. The plus/minus pair within one end is tested jointly, not declared
independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
def passSet (k:ℕ) (ρ b:ℝ):Set (ℕ→ℝ):={u|∀x,|x|≤ρ → (kac k u).eval x≤b}
theorem passSet_measurable (k:ℕ) (ρ b:ℝ):MeasurableSet (passSet k ρ b):=by
  have E:passSet k ρ b=⋂x:ℝ,⋂_h:|x|≤ρ,{u:ℕ→ℝ|(kac k u).eval x≤b}:=by ext;simp [passSet]
  rw [E];apply IsClosed.measurableSet;apply isClosed_iInter;intro x;apply isClosed_iInter;intro _
  apply isClosed_le _ continuous_const
  simp only [kac_eval];fun_prop
theorem passSet_congr (k:ℕ) (ρ b:ℝ) {u v:ℕ→ℝ} (eq:∀j,j < k → u j=v j):u∈passSet k ρ b ↔ v∈passSet k ρ b:=by
  have E(x:ℝ):(kac k u).eval x=(kac k v).eval x:=by
    simp only [kac_eval];exact sum_congr rfl fun j hj=>by rw [eq j (mem_range.mp hj)]
  simp only [passSet,Set.mem_ofPred_eq,E]

def ends (m k:ℕ) (ρ b:ℝ) (u:ℕ→ℝ):Prop:=
  u∈passSet k ρ b ∧ (fun j=>u (revIndex (2*m) j))∈passSet k ρ b
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
omit [IsProbabilityMeasure μ] in
theorem iid_two_blocks (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) (m:ℕ) (ρ b:ℝ):
    μ.real {ω|ends m m ρ b (fun i=>a i ω)}=(μ.real ((fun ω i=>a i ω) ⁻¹' passSet m ρ b))^2:=by
  let I:Set ℕ:=Set.Iio m;let J:Set ℕ:=Set.Ioi m
  have D:Disjoint I J:=by
    apply Set.disjoint_left.mpr;intro j hj hk;change j < m at hj;change m < j at hk;omega
  let F:=fun (v:I→ℝ) (j:ℕ)=>if hj:j < m then v ⟨j,hj⟩ else 0
  let G:=fun (v:J→ℝ) (j:ℕ)=>if hj:j < m then v ⟨2*m-j,by change m < 2*m-j;omega⟩ else 0
  have MF:Measurable F:=by
    apply Measurable.of_eval;intro j;by_cases hj:j < m
    · simpa only [F,dite_eq_left hj] using (measurable_pi_apply (⟨j,hj⟩:I))
    · simpa only [F,dite_eq_right hj] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:(I→ℝ)=>(0:ℝ)))
  have MG:Measurable G:=by
    apply Measurable.of_eval;intro j;by_cases hj:j < m
    · simpa only [G,dite_eq_left hj] using (measurable_pi_apply (⟨2*m-j,by change m < 2*m-j;omega⟩:J))
    · simpa only [G,dite_eq_right hj] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:(J→ℝ)=>(0:ℝ)))
  let P:=passSet m ρ b
  let H:=fun ω i=>a i ω
  let R:=fun ω i=>a (revIndex (2*m) i) ω
  have hP:MeasurableSet P:=passSet_measurable _ _ _
  have z:=(ind.indepFun_set I J D ma).measure_inter_preimage_eq_mul (F⁻¹' P) (G⁻¹' P) (MF hP) (MG hP)
  have Ef:(fun ω (i:I)=>a i ω)⁻¹' (F⁻¹' P)=H⁻¹' P:=by
    ext ω;exact passSet_congr _ _ _ (fun j hj=>by simp [F,hj,H])
  have Eg:(fun ω (i:J)=>a i ω)⁻¹' (G⁻¹' P)=R⁻¹' P:=by
    ext ω;exact passSet_congr _ _ _ (fun j hj=>by simp [G,hj,R,revIndex,show j≤2*m by omega])
  rw [Ef,Eg] at z
  have eq:μ (R⁻¹' P)=μ (H⁻¹' P):=(iid_reindexed_law ind iid ma (revIndex_injective (2*m))).measure_mem_eq hP
  rw [eq] at z
  change (μ (H⁻¹' P ∩ R⁻¹' P)).toReal=(μ (H⁻¹' P)).toReal^2
  rw [z,ENNReal.toReal_mul,sq]
#print axioms iid_two_blocks
end KiwiLean.R033
