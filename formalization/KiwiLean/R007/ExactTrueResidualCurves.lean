import KiwiLean.R007.ExactProjectedGridEscape
import KiwiLean.R007.ExactOrientedLoadLipschitz
/-! One Markov bound simultaneously for BOTH full genuine
comparison curves and both slope tests on a sorted grid. Its constant
is independent of the number of grid times and remains after
regressing out the two area targets and the common free direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
def residualFee {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool):ℝ:=
  ‖signedWing s (flatWing p h)‖+‖signedWing s (trueCutWing p h a)‖+2*‖flatWing p h‖*(b-a)
theorem residualFee_nonneg {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool):0≤residualFee p h s:=by
  unfold residualFee
  exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
theorem true_two_curves_escape {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (g:Bool→FourWing a b)(e:FourWing a b)(N:ℕ)(t:ℕ→ℝ)(start:t 0=a)(last:t N=b)
    (sort:∀i<N,t i≤t (i+1)){R:ℝ}(rp:0<R):
    P.real {w|∃s:Bool,R≤|J (postMap g e (signedWing s (flatWing p h))) w| ∨
      ∃i:ℕ,i≤N ∧ R≤|J (postMap g e (signedWing s (trueCutWing p h (t i)))) w|}≤
     (residualFee p h false+residualFee p h true)/R:=by
  let C:=fun s:Bool=>{w:Ω|R≤|J (postMap g e (signedWing s (flatWing p h))) w|}
  let B:=fun s:Bool=>{w:Ω|∃i:ℕ,i≤N ∧ R≤|J (postMap g e (signedWing s (trueCutWing p h (t i)))) w|}
  have c(s:Bool):P.real (C s)≤‖signedWing s (flatWing p h)‖/R:=by
    let x:=signedWing s (flatWing p h)
    have H:=true_projected_grid_escape J g e (fun _=>x) 0 (fun _=>0) 0 (by intro i hi;omega) rp
    simpa [C,x] using H
  have bnd(s:Bool):P.real (B s)≤(‖signedWing s (trueCutWing p h a)‖+2*‖flatWing p h‖*(b-a))/R:=by
    have H:=true_projected_grid_escape J g e (fun i=>signedWing s (trueCutWing p h (t i))) N t (2*‖flatWing p h‖) (by
      intro i hi
      have K:=oriented_affine_lipschitz p h s (t (i+1)) (t i)
      rwa [abs_of_nonneg (sub_nonneg.mpr (sort i hi))] at K) rp
    simpa only [B,start,last] using H
  have both(s:Bool):P.real (C s∪B s)≤residualFee p h s/R:=by
    apply (measureReal_union_le ..).trans
    apply (add_le_add (c s) (bnd s)).trans_eq
    unfold residualFee;ring
  have U:{w:Ω|∃s:Bool,R≤|J (postMap g e (signedWing s (flatWing p h))) w| ∨
      ∃i:ℕ,i≤N ∧ R≤|J (postMap g e (signedWing s (trueCutWing p h (t i)))) w|}⊆
      (C false∪B false)∪(C true∪B true):=by
    rintro w ⟨s,v⟩;cases s
    · exact Or.inl v
    · exact Or.inr v
  apply (measureReal_mono U).trans
  apply (measureReal_union_le ..).trans
  rw [add_div]
  exact add_le_add (both false) (both true)
#print axioms true_two_curves_escape
end KiwiLean.R007.BlockFourier.MacroBridge
