import KiwiLean.R033.PrefixDyadSum
import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.LiteralSignedReads
/-! Identification of a truncated literal iid polynomial stream with all the
weighted reads of its physical Brownian-coupled blocks. Works forward and
reversed and includes the case where the cutoff itself is a grid point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem original_prefix_as_physical (F:FBM (1/2))(z:DyadicWorld F)(N H:ℕ)(cap:H≤firstDyadSite N)
    (J t:ℝ)(sg flip:Bool):
    let s:ℝ:=if sg then -1 else 1
    (∑j∈range H,pulse t (if flip then J-((j:ℝ)+2) else (j:ℝ)+2)*(s^j*ordinaryPhysicalStream F z j))=
    ∑i∈range N,physicalAtomRead F (2^i) (z i) sg flip (2*(2:ℝ)^i) ((H:ℝ)+2) J t:=by
  let s:ℝ:=if sg then -1 else 1
  have hs:s^2=1:=by cases sg <;>norm_num [s]
  let f:=fun j:ℕ=>pulse t (if flip then J-((j:ℝ)+2) else (j:ℝ)+2)*(s^j*ordinaryPhysicalStream F z j)
  change (∑j∈range H,f j)=_
  rw [prefix_dyad_filter N H cap f]
  apply Finset.sum_congr rfl
  intro i _
  rw [←sampleRead_is_physical F]
  unfold sampleRead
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
#print axioms original_prefix_as_physical
end KiwiLean.R033
