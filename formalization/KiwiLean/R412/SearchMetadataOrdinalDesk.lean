import KiwiLean.R412.SearchStaticLPColumns
import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.RationalRound
import Mathlib.Data.List.NodupEquivFin
/-! Paid bidirectional indices on the actual stored list, not a chosen
Fintype equivalence. There is no default vertex, even if a type is empty.
Semantic reindexing of Weights and Menu only certifies the physical readers. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter Adaptive Bump.Exact Perturbation.Exact
structure FinBook (A:Type) where
  data:List A
  unique:data.Nodup
  total:∀a,a∈data
namespace FinBook
variable {A B I E X J:Type} (b:FinBook A)
abbrev Id:=Fin b.data.length
def equiv [DecidableEq A] : b.Id≃A :=
  List.Nodup.getEquivOfForallMemList b.data b.unique b.total
def locate [DecidableEq A] (k:ℕ) (a:A):b.Id×ℕ :=
  let v:=scanIdx a k b.data
  (⟨v.1,by rw [scanIdx_val];exact List.idxOf_lt_length_iff.mpr (b.total _)⟩,v.2+3)
def fetch (k:ℕ) (i:b.Id):A×ℕ := by
  let v:=ordinalRead b.data i.val
  have E:v.1=some (b.data.get i):=by rw [ordinalRead_val,List.getElem?_eq_getElem i.isLt];rfl
  exact (v.1.get (by rw [E];rfl),v.2*(k+1)+k+3)
theorem locate_spec [DecidableEq A] (k:ℕ) (a:A):
    (b.locate k a).1=b.equiv.symm a ∧ (b.locate k a).2≤1+b.data.length*(k+4)+3 :=
  ⟨Fin.ext (scanIdx_val ..),Nat.add_le_add_right (scanIdx_cost ..) 3⟩
theorem fetch_val (k:ℕ) (i:b.Id): (b.fetch k i).1=b.data.get i := by
  unfold fetch; simp only [ordinalRead_val,List.getElem?_eq_getElem i.isLt,Option.get_some];rfl
theorem fetch_spec [DecidableEq A] (k:ℕ) (i:b.Id):
    (b.fetch k i).1=b.equiv i ∧ (b.fetch k i).2≤(3*b.data.length+2)*(k+1)+k+3 := by
  have L:(ordinalRead b.data i.val).2≤3*b.data.length+2:=(ordinalRead_cost _ _).trans (by have q:=i.isLt;omega)
  exact ⟨b.fetch_val k i,Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ L) k) 3⟩
theorem both_roundtrips [DecidableEq A] (k:ℕ) (a:A) (i:b.Id):
    (b.fetch k (b.locate k a).1).1=a ∧ (b.locate k (b.fetch k i).1).1=i := by
  rw [(b.fetch_spec ..).1,(b.locate_spec ..).1,Equiv.apply_symm_apply,(b.locate_spec ..).1,(b.fetch_spec ..).1,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩
variable (xs:FinBook X) (ls:FinBook I) (es:FinBook E) [DecidableEq X] [DecidableEq I] [DecidableEq E]
def weights (B:Weights I X):Weights ls.Id xs.Id where
  labels:=B.labels.map ls.equiv.symm.toEmbedding
  mass i:=B.mass (ls.equiv i)
  points i:=(B.points (ls.equiv i)).map xs.equiv.symm.toEmbedding
omit [DecidableEq E] in
theorem weights_reads (B:Weights I X) (i:ls.Id) (x:xs.Id):
    (i∈(weights xs ls B).labels ↔ ls.equiv i∈B.labels) ∧
    ((weights xs ls B).mass i=B.mass (ls.equiv i)) ∧
    (x∈(weights xs ls B).points i ↔ xs.equiv x∈B.points (ls.equiv i)) := by
  simp [weights]
def rename (P:Name X E):Name xs.Id es.Id where
  V:=P.V
  F:=P.F
  K:=P.K
  side:=P.side
  u:=P.u
  v:=P.v
  base f:=es.equiv.symm (P.base f)
  reverse:=P.reverse
  back:=P.back
  front:=P.front
  root:=P.root
  leaf:=P.leaf
  tag x:=P.tag (xs.equiv x)
  g:=P.g
  a:=P.a
  b:=P.b
def menu (Z:Menu X I E J):Menu xs.Id ls.Id es.Id J where
  names j:=rename xs es (Z.names j)
  width:=Z.width
  label i:=xs.equiv.symm (Z.label (ls.equiv i))
  raw e x:=Z.raw (es.equiv e) (xs.equiv x)
  forbidden e:=(Z.forbidden (es.equiv e)).map xs.equiv.symm.toEmbedding
  D:=Z.D
  Δ:=Z.Δ
  extras:=Z.extras
theorem menu_reads (Z:Menu X I E J) (i:ls.Id) (x:xs.Id) (e:es.Id) (j:J):
    xs.equiv ((menu xs ls es Z).label i)=Z.label (ls.equiv i) ∧
    ((menu xs ls es Z).raw e x=Z.raw (es.equiv e) (xs.equiv x)) ∧
    (x∈(menu xs ls es Z).forbidden e ↔ xs.equiv x∈Z.forbidden (es.equiv e)) ∧
    ((menu xs ls es Z).names j).tag x=(Z.names j).tag (xs.equiv x) := by
  simp [menu,rename]
#print axioms both_roundtrips
#print axioms weights_reads
#print axioms menu_reads
end FinBook
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
