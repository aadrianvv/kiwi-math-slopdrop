import KiwiLean.R412.SearchTapeRetainedFee
import KiwiLean.R412.RationalColour

/-! Recover the moving signed intervals from the actual support-cell and
coordinate lookups. Empty supported sets consult the distinguished anchor,
nonempty sets use their genuine extrema. Scalar and support queries are
counted for every label, including labels unused by the resulting grid. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X I : Type}

def recordAt (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (f:X→Fraction×ℕ)
    (xs:List X) (z:X) (i:I) :=
  let v:=filterWire (point i) xs
  let a:=extreme false (fun _=>f z) f v.1
  let b:=extreme true (fun _=>f z) f v.1
  let m:=mass i
  ((i,(⟨a.1,b.1,m.1⟩:MarkRecord)),v.2+a.2+b.2+m.2+6)

def markSeeds (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (f:X→Fraction×ℕ)
    (xs:List X) (z:X) (names:List I) := gather (recordAt mass point f xs z) names

theorem markSeeds_spec (B:Bump.Exact.Weights I X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ)
    (f:X→Fraction×ℕ) (F:X→ℚ) (xs:List X) (z:X) (names:List I)
    (N:names.Nodup) (labels:∀i,i∈names ↔ i∈B.labels) (cover:∀x,x∈xs)
    (scalar:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=B.mass i)
    (test:∀i∈names,∀x,(point i x).1=true ↔ x∈B.points i)
    (coord:∀x,(f x).1.valid ∧ (f x).1.read=F x) :
    MarkInputs (markSeeds mass point f xs z names).1 (B.marking z F) := by
  let r:=recordAt mass point f xs z
  have E:(markSeeds mass point f xs z names).1=names.map (fun i=>(r i).1) := gather_rows .. 
  have ids:(names.map (fun i=>(r i).1)).map Prod.fst=names := by rw [List.map_map];change names.map id=names;exact List.map_id names
  refine ⟨by rw [E,ids];exact N,by intro i;rw [E,ids];exact labels i,?_⟩
  intro p hp;rw [E,List.mem_map] at hp;obtain ⟨i,hi,rfl⟩:=hp
  let l:=(filterWire (point i) xs).1
  have S (x) : x∈l ↔ x∈B.points i := by
    rw [show l=xs.filter _ from filterWire_eq ..,List.mem_filter,test i hi, and_iff_right (cover x)]
  let lo:=extreme false (fun _=>f z) f l;let up:=extreme true (fun _=>f z) f l
  have V (t:Bool) : (extreme t (fun _=>f z) f l).1.valid :=
    extreme_holds t _ _ l Fraction.valid (coord z).1 (fun x _=>⟨(coord x).1,(coord x).1⟩)
  have f':(fun i=>(f i).1.read)=F := funext (fun x=>(coord x).2)
  have L:=extreme_low (S:=B.points i) (fun _=>f z) f l S (fun x _=>(coord x).1)
  have U:=extreme_high (S:=B.points i) (fun _=>f z) f l S (fun x _=>(coord x).1)
  rw [f',(coord z).2] at L U
  exact ⟨⟨V false,V true,(scalar i hi).1⟩,L,U,(scalar i hi).2⟩

def recCap (n w k:ℕ) := (1+n*(k+3))+extentCap n w k+extentCap n w k+k+6

theorem recordAt_fee (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (f:X→Fraction×ℕ)
    (xs:List X) (z:X) (i:I) (w k:ℕ)
    (M:(mass i).1.width≤w ∧ (mass i).2≤k) (P:∀x∈xs,(point i x).2≤k)
    (F:∀x,(f x).1.valid ∧ (f x).1.width≤w ∧ (f x).2≤k) :
    (recordAt mass point f xs z i).1.2.fits w ∧ (recordAt mass point f xs z i).2≤recCap xs.length w k := by
  let v:=filterWire (point i) xs
  have vc:=filterWire_fee (point i) xs _ P
  have n:v.1.length≤xs.length := by rw [show v.1=xs.filter _ from filterWire_eq ..];exact List.length_filter_le ..
  have K (a:Bool) : (extreme a (fun _=>f z) f v.1).2≤extentCap xs.length w k := by
    apply (extreme_work a _ f v.1 w k (F z).2.2 (fun x _=>F x)).trans
    unfold extentCap;gcongr
  have W (a:Bool) : (extreme a (fun _=>f z) f v.1).1.width≤w := extreme_holds a (fun _=>f z) f v.1 (fun t:Fraction=>t.width≤w)
    (F z).2.1 (fun x _=>⟨(F x).1,(F x).2.1⟩)
  exact ⟨⟨W false,W true,M.1⟩,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add vc (K false)) (K true)) M.2) 6⟩

theorem markSeeds_fee (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (f:X→Fraction×ℕ)
    (xs:List X) (z:X) (names:List I) (w k:ℕ)
    (M:∀i∈names,(mass i).1.width≤w ∧ (mass i).2≤k) (P:∀i∈names,∀x∈xs,(point i x).2≤k)
    (F:∀x,(f x).1.valid ∧ (f x).1.width≤w ∧ (f x).2≤k) :
    (markSeeds mass point f xs z names).2≤1+names.length*(recCap xs.length w k+3) ∧
    ∀p∈(markSeeds mass point f xs z names).1,p.2.fits w := by
  have A (i) (hi:i∈names) := recordAt_fee mass point f xs z i w k (M i hi) (P i hi) F
  refine ⟨gather_cost _ _ _ (fun i hi=>(A i hi).2),?_⟩
  intro p hp;rw [markSeeds,gather_rows,List.mem_map] at hp;obtain ⟨i,hi,rfl⟩:=hp
  exact (A i hi).1

#print axioms markSeeds_spec
#print axioms markSeeds_fee
end KiwiLean.R412.BitWork
