import KiwiLean.R412.SearchMetadataLabelDeck
import KiwiLean.R412.SearchMetadataDistinct
import KiwiLean.R412.SearchMetadataClockSeeds
import KiwiLean.R412.SearchTapeMarkSeeds
/-! Hand the real dynamic colour evaluator its physical label and incidence
lists. Removing repeats is explicitly billed; restricting to one rail
intersects the two stored point bits before the extrema scan. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Bump.Exact ForestMeter
variable {X I E:Type} [DecidableEq X] [DecidableEq I]
def markPoint (l:LabelBits I X) (s:E→X→Bool×ℕ) (k:ℕ) (e:Option E) (i:I) (x:X) :=
  let p:=flagRead l.point k (i,x);let q:=safeSupport s e x
  (p.1&&q.1,p.2+q.2+3)
def edgeWeights (Z:Weights I X) (S:E→Finset X): Option E→Weights I X
  | none=>Z
  | some e=>Z.onEdge (S e)
theorem markPoint_spec (Z:Weights I X) (S:E→Finset X) (l:LabelBits I X)
    (s:E→X→Bool×ℕ) (k:ℕ) (P:∀i x,(flagRead l.point k (i,x)).1=true↔x∈Z.points i)
    (H:∀e x,(s e x).1=true↔x∈S e) (e:Option E) (i:I) (x:X):
    (markPoint l s k e i x).1=true ↔ x∈(edgeWeights Z S e).points i := by
  cases e <;>simp only [edgeWeights,Weights.onEdge,markPoint,safeSupport,Bool.and_eq_true,P,H,
    Finset.mem_inter,and_true]
def markBatch (l:LabelBits I X) (s:E→X→Bool×ℕ) (k:ℕ) (e:Option E) (mass:I→Fraction×ℕ)
    (val:X→Fraction×ℕ) (xs:List X) (root:X) :=
  let names:=distinctKeys k l.active
  let v:=markSeeds mass (markPoint l s k e) val xs root names.1
  (v.1,names.2+v.2+4)
theorem markBatch_spec (Z:Weights I X) (S:E→Finset X) (l:LabelBits I X)
    (s:E→X→Bool×ℕ) (k:ℕ) (P:∀i x,(flagRead l.point k (i,x)).1=true↔x∈Z.points i)
    (H:∀e x,(s e x).1=true↔x∈S e) (L:∀i,i∈l.active↔i∈Z.labels) (e:Option E)
    (mass:I→Fraction×ℕ) (val:X→Fraction×ℕ) (F:X→ℚ) (xs:List X) (all:∀u,u∈xs) (root:X)
    (M:∀i,(mass i).1.valid ∧ (mass i).1.read=Z.mass i)
    (V:∀u,(val u).1.valid ∧ (val u).1.read=F u) :
    MarkInputs (markBatch l s k e mass val xs root).1 ((edgeWeights Z S e).marking root F) := by
  let U:=distinctKeys k l.active;have K:=distinctKeys_spec k l.active
  have E:(edgeWeights Z S e).labels=Z.labels:=by cases e <;>rfl
  have Q:(edgeWeights Z S e).mass=Z.mass:=by cases e <;>rfl
  exact markSeeds_spec (edgeWeights Z S e) mass (markPoint l s k e) val F xs root U.1 K.1
    (fun i=>(K.2.2 i).trans ((L i).trans (E ▸ Iff.rfl))) all
    (fun i _=>⟨(M i).1,(M i).2.trans (congrFun Q i).symm⟩)
    (fun i _ x=>markPoint_spec Z S l s k P H e i x) V
theorem markBatch_fee (l:LabelBits I X) (s:E→X→Bool×ℕ) (k:ℕ) (e:Option E)
    (mass:I→Fraction×ℕ) (val:X→Fraction×ℕ) (xs:List X) (root:X) (w u:ℕ)
    (M:∀i,(mass i).1.width≤w ∧ (mass i).2≤u) (P:∀e x,(s e x).2≤u)
    (h:1≤u) (V:∀x,(val x).1.valid ∧ (val x).1.width≤w ∧ (val x).2≤u) :
    let b:=((3*l.point.length+1)*(k+1)+3)+u+3+u
    (markBatch l s k e mass val xs root).2≤
      (1+l.active.length*((l.active.length*(k+2+3)+2)+k+5))+
      (1+l.active.length*(recCap xs.length w b+3))+4 := by
  let U:=distinctKeys k l.active;let b:=((3*l.point.length+1)*(k+1)+3)+u+3+u
  have hu:u≤b:=by dsimp only [b];omega
  have paid (i:I) (x:X): (markPoint l s k e i x).2≤b:=by
    have H:(safeSupport s e x).2≤u:=by cases e with | none=>exact h | some e=>exact P e x
    have F:=flagRead_fee l.point k (i,x)
    change (flagRead l.point k (i,x)).2+_+3≤b;dsimp only [b];omega
  have A:=markSeeds_fee mass (markPoint l s k e) val xs root U.1 w b
    (fun i _=>⟨(M i).1,(M i).2.trans hu⟩) (fun i _ x _=>paid i x)
    (fun x=>⟨(V x).1,(V x).2.1,(V x).2.2.trans hu⟩)
  have L:U.1.length≤l.active.length:=(distinctKeys_spec k l.active).2.1
  exact Nat.add_le_add_right (Nat.add_le_add (distinctKeys_fee k l.active _ le_rfl)
    (A.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1))) 4
#print axioms markPoint_spec
#print axioms markBatch_spec
#print axioms markBatch_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
