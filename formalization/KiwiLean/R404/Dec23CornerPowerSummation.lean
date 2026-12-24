import KiwiLean.R404.DyadicPivotalCount
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Genuine coordinate layer summation on the triangular lattice.
Two possible signed positions of each wall are charged. This retains
the 2−5/4 power even in a neighborhood of the four exceptional corner
portals of the inner square. -/
noncomputable section
namespace KiwiLean.R404.ArmScaleCost
open Finset Real
open scoped BigOperators Classical

def poleDepth (z u:ℤ):ℝ:=1+((u-z).natAbs:ℝ)
def twoDepth (s t u:ℤ):ℝ:=min (poleDepth s u) (poleDepth t u)

theorem one_pole_count (A:Finset ℤ)(z:ℤ){L:ℝ}(L1:1≤L):
    ((A.filter fun u=>poleDepth z u<L).card:ℝ)≤3*L:=by
  let n:=⌊L⌋₊
  let I:=Icc (z-(n:ℤ)) (z+(n:ℤ))
  have sub:(A.filter fun u=>poleDepth z u<L)⊆I:=by
    intro u hu
    have low:1+((u-z).natAbs:ℝ)<L:=(mem_filter.mp hu).2
    have d:(u-z).natAbs≤n:=(Nat.le_floor_iff (by linarith only [L1]:0≤L)).mpr (by linarith only [low])
    have absd:|u-z|≤(n:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast d
    have a:=abs_le.mp absd
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have card:I.card=2*n+1:=by dsimp only [I];rw [Int.card_Icc];omega
  have small:((A.filter fun u=>poleDepth z u<L).card:ℝ)≤((2*n+1:ℕ):ℝ):=by exact_mod_cast (Finset.card_le_card sub).trans_eq card
  have nf:(n:ℝ)≤L:=Nat.floor_le (by linarith only [L1])
  push_cast at small
  linarith only [small,nf,L1]

theorem two_pole_count (A:Finset ℤ)(s t:ℤ){L:ℝ}(L1:1≤L):
    ((A.filter fun u=>twoDepth s t u<L).card:ℝ)≤6*L:=by
  let B:=A.filter fun u=>poleDepth s u<L
  let C:=A.filter fun u=>poleDepth t u<L
  have sub:(A.filter fun u=>twoDepth s t u<L)⊆B∪C:=by
    intro u hu
    obtain ⟨ha,h⟩:=mem_filter.mp hu
    rcases (min_lt_iff.mp h) with a|b
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,a⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,b⟩))
  have cap:((A.filter fun u=>twoDepth s t u<L).card:ℝ)≤(B.card:ℝ)+(C.card:ℝ):=by exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le B C)
  have pay: (B.card:ℝ)+(C.card:ℝ)≤3*L+3*L:=add_le_add (one_pole_count A s L1) (one_pole_count A t L1)
  exact (cap.trans pay).trans_eq (by ring)

theorem two_pole_summation (A:Finset ℤ)(s t:ℤ){e R:ℝ}(e0:0≤e)(e1:e<1)(R1:1≤R)
    (bound:∀u∈A,twoDepth s t u≤R):
    (∑u∈A,(twoDepth s t u)^(-e))≤6*dyadicCountConstant e 1*R^(1-e):=by
  apply dyadic_weight_sum A (twoDepth s t) e0 e1 (by norm_num) R1
  · intro u hu
    exact ⟨le_min (by unfold poleDepth;exact le_add_of_nonneg_right (Nat.cast_nonneg _)) (by unfold poleDepth;exact le_add_of_nonneg_right (Nat.cast_nonneg _)),bound u hu⟩
  · intro L L1 _
    simpa only [Real.rpow_one] using two_pole_count A s t L1

def cornerBudget (a b:ℝ):ℝ:=72*dyadicCountConstant a 1*dyadicCountConstant b 1

theorem square_corner_weight_sum (X Y:Finset ℤ)(A:Finset (ℤ×ℤ))(incl:A⊆X×ˢY)
    (s t u v:ℤ){a b R C:ℝ}(a0:0≤a)(a1:a<1)(b0:0≤b)(b1:b<1)(R1:1≤R)(C0:0≤C)
    (xb:∀i∈X,twoDepth s t i≤R)(yb:∀j∈Y,twoDepth u v j≤R)(f:(ℤ×ℤ)→ℝ)
    (point:∀z∈A,f z≤C*((twoDepth s t z.1)^(-a)*(twoDepth u v z.2)^(-b)+
                     (twoDepth s t z.1)^(-b)*(twoDepth u v z.2)^(-a))):
    (∑z∈A,f z)≤C*cornerBudget a b*R^(2-a-b):=by
  let w(z:ℤ×ℤ):=(twoDepth s t z.1)^(-a)*(twoDepth u v z.2)^(-b)+
      (twoDepth s t z.1)^(-b)*(twoDepth u v z.2)^(-a)
  have dep0(x y z:ℤ):0≤twoDepth x y z:=le_min (by unfold poleDepth;positivity) (by unfold poleDepth;positivity)
  have w0(z:ℤ×ℤ):0≤w z:=add_nonneg (mul_nonneg (Real.rpow_nonneg (dep0 _ _ _) _) (Real.rpow_nonneg (dep0 _ _ _) _))
      (mul_nonneg (Real.rpow_nonneg (dep0 _ _ _) _) (Real.rpow_nonneg (dep0 _ _ _) _))
  have cap: (∑z∈A,f z)≤C*∑z∈X×ˢY,w z:=by
    calc _≤∑z∈A,C*w z:=sum_le_sum point
         _=C*∑z∈A,w z:=(Finset.mul_sum _ _ _).symm
         _≤_:=mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg incl (fun z _ _=>w0 z)) C0
  have tensor:(∑z∈X×ˢY,w z)=
    (∑i∈X,(twoDepth s t i)^(-a))*(∑j∈Y,(twoDepth u v j)^(-b))+
    (∑i∈X,(twoDepth s t i)^(-b))*(∑j∈Y,(twoDepth u v j)^(-a)):=by
    simp only [w,Finset.sum_product,Finset.sum_add_distrib,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have sum0(Q:Finset ℤ)(x y:ℤ)(e:ℝ):0≤∑z∈Q,(twoDepth x y z)^(-e):=sum_nonneg (fun _ _=>Real.rpow_nonneg (dep0 _ _ _) _)
  have ha:=two_pole_summation X s t a0 a1 R1 xb
  have hb:=two_pole_summation Y u v b0 b1 R1 yb
  have ha':=two_pole_summation Y u v a0 a1 R1 yb
  have hb':=two_pole_summation X s t b0 b1 R1 xb
  have pair:=add_le_add (mul_le_mul ha hb (sum0 _ _ _ _) ((sum0 _ _ _ _).trans ha))
    (mul_le_mul hb' ha' (sum0 _ _ _ _) ((sum0 _ _ _ _).trans hb'))
  have R0:=zero_lt_one.trans_le R1
  have ex:R^(1-a)*R^(1-b)=R^(2-a-b):=by rw [←Real.rpow_add R0];congr 1;ring
  rw [tensor] at cap
  apply cap.trans ((mul_le_mul_of_nonneg_left pair C0).trans_eq ?_)
  rw [←ex,cornerBudget]
  ring

#print axioms two_pole_summation
#print axioms square_corner_weight_sum
end KiwiLean.R404.ArmScaleCost