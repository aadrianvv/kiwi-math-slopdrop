import KiwiLean.R033.InterleavedIID
import KiwiLean.R033.PhysicalOrderDefs
/-! Identifies the signed atomic block notation with the ordinary finite
iid Kac coefficient vector. No equality in law substitutes for this identity:
the comparison uses the same samples in both coefficient orderings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem literal_pair_sum {n:ℕ}(v:(Fin n→ℝ)×(Fin n→ℝ))(w:ℕ→ℝ){s:ℝ}(hs:s^2=1):
    (∑j:Fin (n*2),w j.val*(s^j.val*interleavePair n v j))=
      (∑j:Fin n,w (2*j.val)*v.1 j)+(∑j:Fin n,w (2*j.val+1)*(s*v.2 j)):=by
  let f:=fun j:Fin (n*2)=>w j.val*(s^j.val*interleavePair n v j)
  change ∑j,f j=_
  rw [←finProdFinEquiv.sum_comp f,Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have val:(finProdFinEquiv (j,(0:Fin 2))).val=2*j.val:=by change 0+2*j.val=_;omega
    simp only [f,val,(interleave_at_pair v j).1,pow_mul,hs,one_pow,one_mul]
  · apply Finset.sum_congr rfl
    intro j _
    have val:(finProdFinEquiv (j,(1:Fin 2))).val=2*j.val+1:=by change 1+2*j.val=_;omega
    simp only [f,val,(interleave_at_pair v j).2,pow_succ,pow_mul,hs,one_pow,one_mul]

def sampleRead {d:ℕ}(v:Fin d→ℝ)(q r J t:ℝ)(sg flip:Bool):ℝ:=
  ∑j:Fin d,(if q+(j.val:ℝ)<r then pulse t (if flip then J-(q+(j.val:ℝ)) else q+(j.val:ℝ)) else 0)*
       ((if sg then (-1:ℝ) else 1)^j.val*v j)

theorem sampleRead_is_physical (F:FBM (1/2)){n:ℕ}(z:SignBlock F n) (q r J t:ℝ)(sg flip:Bool):
    sampleRead (interleavePair n (z.2.1.1,z.2.2.1)) q r J t sg flip=physicalAtomRead F n z sg flip q r J t:=by
  let s:ℝ:=if sg then -1 else 1
  have sq:s^2=1:=by cases sg <;>norm_num [s]
  let w:=fun j:ℕ=> if q+(j:ℝ)<r then pulse t (if flip then J-(q+(j:ℝ)) else q+(j:ℝ)) else 0
  change (∑j:Fin (n*2),w j.val*(s^j.val*interleavePair n (z.2.1.1,z.2.2.1) j))=_
  rw [literal_pair_sum _ w sq]
  unfold physicalAtomRead
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [w,signPosition,signLetter,Sum.elim_inl,Nat.cast_mul,Nat.cast_ofNat,zeroExtend,dite_eq_left j.isLt]
    split_ifs <;>simp_all
  · apply Finset.sum_congr rfl
    intro j _
    simp only [w,signPosition,signLetter,Sum.elim_inr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,zeroExtend,dite_eq_left j.isLt,←add_assoc,ite_mul,zero_mul,s]
#print axioms literal_pair_sum
#print axioms sampleRead_is_physical
end KiwiLean.R033
