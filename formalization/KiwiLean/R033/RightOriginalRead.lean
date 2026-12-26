import KiwiLean.R033.RightSignBlock
import KiwiLean.R033.LiteralSignedReads
import KiwiLean.R033.PrefixDyadSum
import KiwiLean.R033.PhysicalStreamDefs
/-! Identifies the right-frequency reads with the literal iid polynomial
prefix on the same physical sample, including the zero frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
def rightSample {d:ℕ}(v:Fin d→ℝ)(q r J w R:ℝ)(sg flip:Bool):ℝ:=
  ∑j:Fin d,(if q+(j.val:ℝ)<r then rightWeight flip w R J (q+(j.val:ℝ)) else 0)*
    ((if sg then (-1:ℝ) else 1)^j.val*v j)
theorem rightSample_is_physical (F:FBM (1/2)){n:ℕ}(z:SignBlock F n) (q r J w R:ℝ)(sg flip:Bool):
    rightSample (interleavePair n (z.2.1.1,z.2.2.1)) q r J w R sg flip=rightAtom F z sg flip w R J q r:=by
  let s:ℝ:=if sg then -1 else 1
  have sq:s^2=1:=by cases sg <;>norm_num [s]
  let f:=fun j:ℕ=> if q+(j:ℝ)<r then rightWeight flip w R J (q+(j:ℝ)) else 0
  change (∑j:Fin (n*2),f j.val*(s^j.val*interleavePair n (z.2.1.1,z.2.2.1) j))=_
  rw [literal_pair_sum _ f sq]
  unfold rightAtom
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [f,signPosition,signLetter,Sum.elim_inl,Nat.cast_mul,Nat.cast_ofNat,zeroExtend,dite_eq_left j.isLt]
    split_ifs <;>simp_all
  · apply Finset.sum_congr rfl
    intro j _
    simp only [f,signPosition,signLetter,Sum.elim_inr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,zeroExtend,dite_eq_left j.isLt,←add_assoc,ite_mul,zero_mul,s]
theorem right_original_prefix (F:FBM (1/2))(z:DyadicWorld F)(N H:ℕ)(cap:H≤firstDyadSite N)
    (J w R:ℝ)(sg flip:Bool):
    let s:ℝ:=if sg then -1 else 1
    (∑j∈range H,rightWeight flip w R J ((j:ℝ)+2)*(s^j*ordinaryPhysicalStream F z j))=
    ∑i∈range N,rightAtom F (z i) sg flip w R J (2*(2:ℝ)^i) ((H:ℝ)+2):=by
  let s:ℝ:=if sg then -1 else 1
  have hs:s^2=1:=by cases sg <;>norm_num [s]
  let f:=fun j:ℕ=>rightWeight flip w R J ((j:ℝ)+2)*(s^j*ordinaryPhysicalStream F z j)
  change (∑j∈range H,f j)=_
  rw [prefix_dyad_filter N H cap f]
  apply Finset.sum_congr rfl
  intro i _
  rw [←rightSample_is_physical F]
  unfold rightSample
  apply Finset.sum_congr rfl
  intro v _
  have loc : ((firstDyadSite i+v.val:ℕ):ℝ)+2=2*(2:ℝ)^i+(v.val:ℝ):=by
    have e: firstDyadSite i+v.val+2=2*(2:ℕ)^i+v.val:=
      (physical_site i v).trans (congrArg (fun t:ℕ=>t+v.val) (Nat.mul_comm (2^i) 2))
    exact_mod_cast e
  have cut:(2*(2:ℝ)^i+(v.val:ℝ)<(H:ℝ)+2)↔firstDyadSite i+v.val<H:=by
    rw [←loc,add_lt_add_iff_right]
    exact_mod_cast Iff.rfl
  simp only [f,cut,loc,first_dyad_pow hs,raw_dyad_site,dyadRawProjection]
  by_cases h:firstDyadSite i+v.val<H <;>simp only [h,ite_true,ite_false,zero_mul,s]
#print axioms right_original_prefix
end KiwiLean.R033
