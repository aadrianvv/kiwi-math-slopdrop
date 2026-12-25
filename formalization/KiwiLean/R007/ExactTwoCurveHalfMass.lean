import KiwiLean.R007.ExactTrueResidualCurves
import KiwiLean.R007.ExactPhysicalSharedWall
/-! Correctly conditioned two-area base: at least half the residual
Gaussian mass keeps all true late count/min cuts above a common
finite lower bound. This remains uniform for any sorted grid size N. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω I:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
def sortedLoad {a b:ℝ}(p:0<a)(h:a≤b)(N:ℕ)(t:ℕ→ℝ)(j:Bool×Option (Fin (N+1))):FourWing a b:=
  match j.2 with
  | none=>signedWing j.1 (flatWing p h)
  | some k=>signedWing j.1 (trueCutWing p h (t k))
def curveRadius {a b:ℝ}(p:0<a)(h:a≤b):ℝ:=2*(residualFee p h false+residualFee p h true)+1

theorem actual_two_curve_base_floor {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (N:ℕ)(t:ℕ→ℝ)(st:t 0=a)(en:t N=b)(sd:∀i<N,t i≤t (i+1))
    (lab:I→Bool×Option (Fin (N+1)))(z:Bool→ℝ)(d:I→ℝ)(B:ℝ)
    (u:FourWing a b):
    let G:=truePin p h
    let f:=fun i=>sortedLoad p h N t (lab i)
    (∀i,-B≤d i+pinShift G z (f i))→
    (1/2:ℝ)≤P.real {w|∀i,-(curveRadius p h+B)≤projectedBase J (fun i=>removeCharges G (f i)) (fun i=>d i+pinShift G z (f i)) u w i}:=by
  intro G f lower
  let L:=residualFee p h false+residualFee p h true
  let R:=curveRadius p h
  have lp:0≤L:=add_nonneg (residualFee_nonneg ..) (residualFee_nonneg ..)
  have re:R=2*L+1:=rfl
  have rp:0<R:=by rw[re];linarith
  let A:Set Ω:={w|∃s:Bool,R≤|J (postMap G u (signedWing s (flatWing p h))) w| ∨
      ∃i:ℕ,i≤N ∧ R≤|J (postMap G u (signedWing s (trueCutWing p h (t i)))) w|}
  let C:Set Ω:={w|∀i,-(R+B)≤projectedBase J (fun i=>removeCharges G (f i)) (fun i=>d i+pinShift G z (f i)) u w i}
  have ab:P.real A≤L/R:=true_two_curves_escape p h J G u N t st en sd rp
  have small:P.real A≤1/2:=ab.trans ((div_le_iff₀ rp).mpr (by rw [re];linarith))
  have sub:(univ:Set Ω)⊆A∪C:=by
    intro w _;by_cases W:w∈A
    · exact Or.inl W
    · right;intro i
      have K: |J (postMap G u (f i)) w|<R:=by
        apply lt_of_not_ge;intro val;apply W
        refine ⟨(lab i).1,?_⟩
        rcases E:(lab i).2 with _|k
        · left;simpa only [f,sortedLoad,E] using val
        · right;refine ⟨k.val,by omega,?_⟩
          simpa only [f,sortedLoad,E] using val
      have U:=le_of_lt (abs_lt.mp K).1
      change -(R+B)≤J (postMap G u (f i)) w+(d i+pinShift G z (f i))
      linarith only[U,lower i]
  have F:1≤P.real A+P.real C:=by
    simpa only [probReal_univ] using (measureReal_mono (μ:=P) sub).trans (measureReal_union_le (μ:=P) A C)
  change 1/2≤P.real C
  linarith
#print axioms actual_two_curve_base_floor
end KiwiLean.R007.BlockFourier.MacroBridge
