import KiwiLean.R007.IndependentSizeReserve
/-! An exact two-partition reserve. At a common Durfee side, the two
signed comparison fields are independent before the size conditions.
The two exact sizes reduce to a bridge in the signed fields and a
single independent lattice atom. In particular we do not square
any conditioned one-field survival probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def regroup {α β γ δ:Type*} (z:(α×β)×(γ×δ)):(α×γ)×(β×δ):=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem regroup_law {α β γ δ:Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    [Countable α] [Countable β] [Countable γ] [Countable δ]
    (a:Measure α) (b:Measure β) (c:Measure γ) (d:Measure δ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving regroup ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun z=>?_)⟩
  rcases z with ⟨⟨x,u⟩,y,v⟩
  have E:regroup ⁻¹' {((x,u),(y,v))}={((x,y),(u,v))}:=by
    ext z
    rcases z with ⟨⟨a,b⟩,c,d⟩
    simp [regroup,and_assoc,and_left_comm]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),E]
  simp only [←Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

abbrev SignedWings (d:ℕ):=(Fin d→ℤ)×(Fin d→ℤ)

def orientFour {d:ℕ} (v:ArrayPair d × ArrayPair d):ArrayPair d × ArrayPair d :=
  ((v.1.1,v.2.1),(v.2.2,v.1.2))

def splitFour {d:ℕ} (v:ArrayPair d × ArrayPair d):SignedWings d × ArrayPair d :=
  let w:=orientFour v
  ((contrastRow w.1,contrastRow w.2),(minimumRow w.1,minimumRow w.2))

theorem four_independent_fields (q:Tilt) (d:ℕ):
    MeasurePreserving (@splitFour d) ((pairLaw q d).prod (pairLaw q d))
      (((contrastLaw q d).prod (contrastLaw q d)).prod (pairLaw (squaredTilt q) d)) := by
  let W:=wingLaw q d
  let C:=contrastLaw q d
  let S:=wingLaw (squaredTilt q) d
  have I:MeasurePreserving id (W.prod W) (W.prod W):=MeasurePreserving.id _
  have J:MeasurePreserving Prod.swap (W.prod W) (W.prod W):=Measure.measurePreserving_swap
  have H:=regroup_law W W W W
  have Z:=every_signed_cut_and_independent_minimum q d
  exact (regroup_law C S C S).comp ((Z.prod Z).comp ((I.prod J).comp H))

def positiveMass {d:ℕ} (z:Fin d→ℤ):ℕ:=arrayMass fun i=>(z i).toNat
def negativeMass {d:ℕ} (z:Fin d→ℤ):ℕ:=arrayMass fun i=>(-z i).toNat
def leftBase {d:ℕ} (z:SignedWings d):ℕ:=d^2+positiveMass z.1+negativeMass z.2
def rightBase {d:ℕ} (z:SignedWings d):ℕ:=d^2+negativeMass z.1+positiveMass z.2
def commonCharge {d:ℕ} (l:ArrayPair d):ℕ:=arrayMass l.1+arrayMass l.2
def pairSafe {d:ℕ} (z:SignedWings d):Prop:=
  (∀k≤d,0≤cutOfContrast k z.1) ∧ (∀k≤d,0≤cutOfContrast k z.2)

private theorem wing_rebuild {d:ℕ} (v:ArrayPair d):
    arrayMass v.1=positiveMass (contrastRow v)+arrayMass (minimumRow v) ∧
    arrayMass v.2=negativeMass (contrastRow v)+arrayMass (minimumRow v) := by
  constructor <;> (first | unfold positiveMass arrayMass | unfold negativeMass arrayMass) <;> rw [←sum_add_distrib] <;> apply sum_congr rfl <;>
    intro i _ <;> rw [←Nat.mul_add] <;> congr 1 <;> dsimp [contrastRow,minimumRow] <;> omega

theorem common_area_identities {d:ℕ} (v:ArrayPair d×ArrayPair d):
    sizeOfArrays d v.1=leftBase (splitFour v).1+commonCharge (splitFour v).2 ∧
    sizeOfArrays d v.2=rightBase (splitFour v).1+commonCharge (splitFour v).2 := by
  have X:=wing_rebuild (orientFour v).1
  have Y:=wing_rebuild (orientFour v).2
  dsimp only [orientFour] at X Y
  dsimp only [sizeOfArrays,leftBase,rightBase,commonCharge,splitFour,orientFour]
  constructor <;> omega

theorem two_signed_cut_fields {d:ℕ} (v:ArrayPair d×ArrayPair d)
    (h:sizeOfArrays d v.1=sizeOfArrays d v.2):
    Dominates (DurfeeCode.mk d v.1).shape (DurfeeCode.mk d v.2).shape ↔ pairSafe (splitFour v).1 := by
  rw [pair_array_comparison (DurfeeCode.mk d v.1) (DurfeeCode.mk d v.2) (by simpa only [DurfeeCode.area] using h)]
  change ((∀k≤max d d, _ ≤ _) ∧ (∀k≤max d d, _ ≤ _)) ↔ _
  rw [max_self]
  unfold pairSafe splitFour orientFour
  simp only [contrast_cut]
  constructor <;> rintro ⟨F,G⟩ <;> constructor <;> intro k hk
  · have H:=F k hk
    simp only [DurfeeCode.rowTest,ite_eq_left hk] at H
    omega
  · have H:=G k hk
    simp only [DurfeeCode.colTest,ite_eq_left hk] at H
    omega
  · have H:=F k hk
    simp only [DurfeeCode.rowTest,ite_eq_left hk]
    omega
  · have H:=G k hk
    simp only [DurfeeCode.colTest,ite_eq_left hk]
    omega

open Classical in
/-- The probability of actual ordered comparison with BOTH areas equal
to n, before mixing over the two independent Durfee side choices. -/
theorem equal_side_comparison_price (q:Tilt) (d n:ℕ):
    ((pairLaw q d).prod (pairLaw q d))
      {v|sizeOfArrays d v.1=n ∧ sizeOfArrays d v.2=n ∧
        Dominates (DurfeeCode.mk d v.1).shape (DurfeeCode.mk d v.2).shape} =
      ∫⁻z, (if pairSafe z ∧ leftBase z=rightBase z then
        pairLaw (squaredTilt q) d {l|leftBase z+commonCharge l=n} else 0)
          ∂((contrastLaw q d).prod (contrastLaw q d)) := by
  classical
  let B:Set (SignedWings d × ArrayPair d):={s| (pairSafe s.1 ∧ leftBase s.1=rightBase s.1) ∧
    leftBase s.1+commonCharge s.2=n}
  have HB:MeasurableSet B:=(Set.to_countable B).measurableSet
  have E: {v:ArrayPair d×ArrayPair d|sizeOfArrays d v.1=n ∧ sizeOfArrays d v.2=n ∧
      Dominates (DurfeeCode.mk d v.1).shape (DurfeeCode.mk d v.2).shape} = splitFour ⁻¹' B := by
    ext v
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    have A:=common_area_identities v
    constructor
    · rintro ⟨L,R,P⟩
      exact ⟨⟨(two_signed_cut_fields v (L.trans R.symm)).mp P,by omega⟩,by omega⟩
    · rintro ⟨⟨P,Q⟩,R⟩
      exact ⟨by omega,by omega,(two_signed_cut_fields v (by omega)).mpr P⟩
  rw [E,(four_independent_fields q d).measure_preimage HB.nullMeasurableSet,Measure.prod_apply HB]
  apply lintegral_congr;intro z
  by_cases P:pairSafe z ∧ leftBase z=rightBase z
  · rw [ite_eq_left P];congr 1;ext l;change ((_ ∧ _) ∧ _)↔_;simp [P]
  · rw [ite_eq_right P]
    have F:Prod.mk z ⁻¹' B=∅:=by ext l;change ((_ ∧ _) ∧ _)↔False;simp [P]
    rw [F,measure_empty]

#print axioms four_independent_fields
#print axioms equal_side_comparison_price
end KiwiLean.R007.BlockFourier
