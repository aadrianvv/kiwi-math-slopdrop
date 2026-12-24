import KiwiLean.R007.GeometricMinSplit
import KiwiLean.R007.NormalizedEndpoints
/-! An exact reserve for a single graphical or conjugate-comparison
partition: the entire row of minima remains fresh after observing
all signed cut tests. The doubled charge and its parity are explicit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def squaredTilt (q:Tilt):Tilt:=⟨(q:ℝ)^2,pow_pos q.property.1 _,
  pow_lt_one₀ q.property.1.le q.property.2 (by norm_num)⟩

theorem minSuccess_tilt (q:Tilt) (i:ℕ) :
    minSuccess (geomSuccess q i)=geomSuccess (squaredTilt q) i := by
  apply Subtype.ext
  change 1-(1-(1-(q:ℝ)^(i+1)))^2=1-((q:ℝ)^2)^(i+1)
  rw [sub_sub_cancel,pow_right_comm]

def contrastRow {d:ℕ} (v:ArrayPair d):Fin d→ℤ:=fun i=>(v.1 i:ℤ)-(v.2 i:ℤ)
def minimumRow {d:ℕ} (v:ArrayPair d):Fin d→ℕ:=fun i=>min (v.1 i) (v.2 i)
def splitRows {d:ℕ} (v:ArrayPair d): (Fin d→ℤ)×(Fin d→ℕ):=(contrastRow v,minimumRow v)
def contrastLaw (q:Tilt) (d:ℕ):Measure (Fin d→ℤ):=Measure.pi fun i=>signedLaw (geomSuccess q i.val)
instance (q:Tilt) (d:ℕ):IsProbabilityMeasure (contrastLaw q d):=by
  have (i:Fin d):IsProbabilityMeasure (signedLaw (geomSuccess q i.val)):= signedLaw_prob _ (geomSuccess_ne_zero q _)
  unfold contrastLaw;infer_instance

theorem every_signed_cut_and_independent_minimum (q:Tilt) (d:ℕ) :
  MeasurePreserving (@splitRows d) (pairLaw q d)
    ((contrastLaw q d).prod (wingLaw (squaredTilt q) d)) := by
  let G(i:Fin d):Measure ℕ:=geometricMeasure (geomSuccess q i.val)
  let D(i:Fin d):Measure ℤ:=signedLaw (geomSuccess q i.val)
  let L(i:Fin d):Measure ℕ:=geometricMeasure (geomSuccess (squaredTilt q) i.val)
  have pd(i:Fin d):IsProbabilityMeasure (D i):=signedLaw_prob _ (geomSuccess_ne_zero q _)
  have cg(i:Fin d):IsProbabilityMeasure (G i):=by dsimp [G];infer_instance
  have cl(i:Fin d):IsProbabilityMeasure (L i):=by dsimp [L];infer_instance
  have S(i:Fin d):MeasurePreserving splitPair ((G i).prod (G i)) ((D i).prod (L i)) := by
    refine ⟨measurable_of_countable _,?_⟩
    exact (geometric_pair_split _ (geomSuccess_ne_zero q i.val)).trans (by rw [minSuccess_tilt])
  let g:=measurePreserving_arrowProdEquivProdArrow ℕ ℕ (Fin d) G G
  let h:=measurePreserving_arrowProdEquivProdArrow ℤ ℕ (Fin d) D L
  exact h.comp ((measurePreserving_pi (fun i=>(G i).prod (G i)) (fun i=>(D i).prod (L i)) S).comp g.symm)

def cutOfContrast {d:ℕ} (k:ℕ) (D:Fin d→ℤ):ℤ:=∑i:Fin d,((min k (i.val+1):ℕ):ℤ)*D i
def passes {d:ℕ} (shift:ℕ→ℕ) (D:Fin d→ℤ):Prop:=∀k≤d,cutOfContrast k D+(shift k:ℤ)≤0
def areaBase {d:ℕ} (D:Fin d→ℤ):ℕ:=d^2+arrayMass (fun i=>absCount (D i))

theorem contrast_cut {d:ℕ} (k:ℕ) (v:ArrayPair d) :
    cutOfContrast k (contrastRow v)=(cappedMass k v.1:ℤ)-(cappedMass k v.2:ℤ) := by
  unfold cutOfContrast contrastRow cappedMass;push_cast;rw [←sum_sub_distrib]
  exact sum_congr rfl fun _ _=>mul_sub _ _ _

theorem cut_passes {d:ℕ} (shift:ℕ→ℕ) (v:ArrayPair d) :
    gapTests shift ⟨d,v⟩ ↔ passes shift (contrastRow v) := by
  unfold gapTests passes
  simp only [contrast_cut];constructor <;> intro H k hk <;> specialize H k hk <;> omega

theorem area_joint {d:ℕ} (v:ArrayPair d) :
    sizeOfArrays d v=areaBase (contrastRow v)+2*arrayMass (minimumRow v) := by
  unfold sizeOfArrays areaBase arrayMass
  rw [mul_sum]
  have hcoord (i:Fin d): v.1 i+v.2 i=absCount (contrastRow v i)+2*minimumRow v i := by
    dsimp [contrastRow,absCount,minimumRow];omega
  have E:(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*v.2 i)=
    (∑i:Fin d,(i.val+1)*absCount (contrastRow v i))+(∑i:Fin d,2*((i.val+1)*minimumRow v i)) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    rw [←Nat.mul_add,hcoord]
    ring
  simpa only [Nat.add_assoc] using congrArg (fun a=>d^2+a) E

open Classical in
/-- All true capped tests may be imposed before sampling the reserve
array. The exact lattice parity is retained (no continuous shortcut). -/
theorem one_partition_exact_reserve (q:Tilt) (d n:ℕ) (shift:ℕ→ℕ):
    (pairLaw q d) {v | gapTests shift ⟨d,v⟩ ∧ sizeOfArrays d v=n} =
      ∫⁻D, (if passes shift D then
        wingLaw (squaredTilt q) d {l | areaBase D+2*arrayMass l=n} else 0)
          ∂contrastLaw q d := by
  classical
  let B:Set ((Fin d→ℤ)×(Fin d→ℕ)):= {z | passes shift z.1 ∧ areaBase z.1+2*arrayMass z.2=n}
  have HB:MeasurableSet B := (Set.to_countable B).measurableSet
  have E:{v:ArrayPair d | gapTests shift ⟨d,v⟩ ∧ sizeOfArrays d v=n}=splitRows ⁻¹' B := by
    ext v;change _ ↔ passes shift (contrastRow v) ∧ areaBase (contrastRow v)+2*arrayMass (minimumRow v)=n
    rw [←cut_passes,←area_joint];rfl
  rw [E,(every_signed_cut_and_independent_minimum q d).measure_preimage HB.nullMeasurableSet,Measure.prod_apply HB]
  apply lintegral_congr;intro D
  by_cases P:passes shift D
  · rw [ite_eq_left P];congr 1;ext l;change (passes shift D ∧ _)↔_;simp [P]
  · rw [ite_eq_right P];have F:Prod.mk D ⁻¹' B=∅:=by ext l;change (passes shift D ∧ _)↔False;simp [P]
    rw [F,measure_empty]

#print axioms every_signed_cut_and_independent_minimum
#print axioms one_partition_exact_reserve
end KiwiLean.R007.BlockFourier
