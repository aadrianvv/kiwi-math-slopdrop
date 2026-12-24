import KiwiLean.R007.FiberBallotMass
/-! Unconditional finite bound on the literal uniform partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset YoungDiagram
open scoped ENNReal

theorem side_le_area {d:ℕ} (v:ArrayPair d):d≤sizeOfArrays d v := by
  change d≤d^2+arrayMass v.1+arrayMass v.2
  rw [pow_two];have H:=Nat.le_mul_self d;omega

abbrev BC (n:ℕ):=Σ d:Fin (n+1),AFiber n d.val
def boundCode (n:ℕ):(atArea n) ≃ BC n where
  toFun x:= ⟨⟨x.val.d,Nat.lt_succ_of_le ((side_le_area x.val.counts).trans_eq x.property)⟩,
    ⟨x.val.counts,x.property⟩⟩
  invFun x:= ⟨⟨x.1.val,x.2.val⟩,x.2.property⟩
  left_inv x:=by rcases x with ⟨⟨d,v⟩,h⟩;rfl
  right_inv x:=by rcases x with ⟨⟨d,h⟩,v⟩;rfl
def goodCode (n:ℕ):{x:atArea n // cGood x.val.counts} ≃
    Σd:Fin (n+1),{v:AFiber n d.val // cGood v.val} where
  toFun x:=let y:=boundCode n x.val;⟨y.1,⟨y.2,x.property⟩⟩
  invFun x:=⟨(boundCode n).symm ⟨x.1,x.2.val⟩,x.2.property⟩
  left_inv x:=by rcases x with ⟨⟨⟨d,v⟩,h⟩,H⟩;rfl
  right_inv x:=by rcases x with ⟨⟨d,h⟩,⟨v,H⟩⟩;rfl

def isConj {n:ℕ} (p:Nat.Partition n):Prop:=
  Dominates (ofPartition p.conjugate) (ofPartition p)
theorem isConj_code {n:ℕ} (p:Nat.Partition n):isConj p↔cGood (encodePart p).counts := by
  have E:ofPartition p.conjugate=(ofPartition p).transpose:=by simp [Nat.Partition.conjugate]
  change Dominates (ofPartition p.conjugate) (ofPartition p)↔gapTests (fun _=>0) (encodePart p)
  rw [E,←encode_shape p,conjugate_array_comparison]
  simp [gapTests]
def goodPart (n:ℕ):{p:Nat.Partition n // isConj p}≃{u:atArea n // cGood u.val.counts}:=
 (codesAtSize n).subtypeEquiv (p:=isConj) (q:=fun u=>cGood u.val.counts) isConj_code

theorem uniform_conjugate_count (n:ℕ):
    Nat.card (Nat.Partition n)≤Nat.card {p:Nat.Partition n // isConj p}*(1+n) := by
  classical
  let _fin (d:Fin (n+1)):Finite (AFiber n d.val):=Finite.of_equiv _ (sizedSideArrays n d.val)
  rw [Nat.card_congr ((codesAtSize n).trans (boundCode n)),
    Nat.card_congr ((goodPart n).trans (goodCode n))]
  change Nat.card (Σd:Fin (n+1),AFiber n d.val)≤_
  rw [Nat.card_sigma,Nat.card_sigma,sum_mul]
  exact sum_le_sum fun d _=>fiber_conjugate_count n d.val

local instance (n:ℕ):MeasurableSpace (Nat.Partition n):=⊤
local instance (n:ℕ):DiscreteMeasurableSpace (Nat.Partition n):=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)

/-- The probability in the statement is literally uniform on all
ordinary partitions of the specified integer, including odd n. -/
theorem uniform_conjugate_lower_bound (n:ℕ):
    1/(1+(n:ℝ)) ≤ (conjugateProbability n).toReal := by
  classical
  let s:Set (Nat.Partition n):={p|isConj p}
  have fin:s.Finite:=s.toFinite
  have cnt:Measure.count s=(Nat.card s:ℝ≥0∞):=by
    rw [Measure.count_apply_finite s fin,Nat.card_coe_set_eq,s.ncard_eq_toFinset_card fin]
  have Z:0<(Fintype.card (Nat.Partition n):ℝ):=by exact_mod_cast Fintype.card_pos
  have P:0<1+(n:ℝ):=by positivity
  change _ ≤ (uniformOn (Set.univ:Set (Nat.Partition n)) s).toReal
  rw [uniformOn_univ,cnt,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_le_div_iff₀ P Z,one_mul]
  have H:=uniform_conjugate_count n
  rw [Nat.card_eq_fintype_card (α:=Nat.Partition n)] at H
  exact_mod_cast H

#print axioms uniform_conjugate_lower_bound
end KiwiLean.R007.Switch
