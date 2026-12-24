import KiwiLean.S0047.CriticalHookYoungDiagonal
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The literal one-box Young branching matrices on all finite diagrams,
with no degree cutoff or boundary assumption.  Their commutator is the identity:
a two-step up/down path differs from a down/up path by exactly the stationary path. -/
namespace KiwiLean.S0047.CriticalHook.YoungGraph
open Finset
noncomputable section
open scoped Classical
abbrev Vec := YoungDiagram →₀ ℕ

def diagrams (n : ℕ) : Finset YoungDiagram :=
  (univ : Finset (Nat.Partition n)).image YoungDiagram.ofPartition

@[simp] lemma mem_diagrams {n : ℕ} {p : YoungDiagram} : p ∈ diagrams n ↔ p.card = n := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩:=mem_image.mp h
    exact YoungDiagram.card_ofPartition q
  · intro h
    exact mem_image.mpr ⟨p.toPartition h,mem_univ _,YoungDiagram.ofPartition_toPartition h⟩

def upNeighbors (p : YoungDiagram) := (diagrams (p.card+1)).filter (p≤·)
def downNeighbors (p : YoungDiagram) :=
  (diagrams (p.card-1)).filter fun q=>q≤p ∧ q.card+1=p.card

@[simp] lemma mem_up {p q : YoungDiagram} : q∈upNeighbors p ↔ p≤q ∧ q.card=p.card+1 := by
  simp [upNeighbors,and_comm]

@[simp] lemma mem_down {p q : YoungDiagram} : q∈downNeighbors p ↔ q≤p ∧ q.card+1=p.card := by
  simp only [downNeighbors,mem_filter,mem_diagrams]
  constructor
  · exact And.right
  · intro h; exact ⟨by omega,h⟩

def commonUp (p q : YoungDiagram) := (upNeighbors p).filter fun w=>q∈downNeighbors w
def commonDn (p q : YoungDiagram) := (downNeighbors p).filter fun w=>q∈upNeighbors w

lemma commonUp_mem {p q z : YoungDiagram} (same:p.card=q.card) :
    z∈commonUp p q ↔ p≤z ∧ q≤z ∧ z.card=p.card+1 := by
  simp only [commonUp,mem_filter,mem_up,mem_down]
  constructor
  · rintro ⟨⟨a,b⟩,c,_⟩;exact ⟨a,c,b⟩
  · rintro ⟨a,b,c⟩;exact ⟨⟨a,c⟩,b,by omega⟩

lemma commonDn_mem {p q z : YoungDiagram} (same:p.card=q.card) :
    z∈commonDn p q ↔ z≤p ∧ z≤q ∧ z.card+1=p.card := by
  simp only [commonDn,mem_filter,mem_up,mem_down]
  constructor
  · rintro ⟨⟨a,b⟩,c,_⟩;exact ⟨a,c,b⟩
  · rintro ⟨a,b,c⟩;exact ⟨⟨a,c⟩,b,by omega⟩

def upEq {p q : YoungDiagram} (same:p.card=q.card) : ↥(commonUp p q) ≃ Above p q where
  toFun x:= ⟨x.val,(commonUp_mem same).mp x.property⟩
  invFun x:= ⟨x.val,(commonUp_mem same).mpr x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

def dnEq {p q : YoungDiagram} (same:p.card=q.card) : ↥(commonDn p q) ≃ Below p q where
  toFun x:= ⟨x.val,(commonDn_mem same).mp x.property⟩
  invFun x:= ⟨x.val,(commonDn_mem same).mpr x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem path_commutator (p q : YoungDiagram) :
    (commonUp p q).card=(if p=q then 1 else 0)+(commonDn p q).card := by
  by_cases same:p.card=q.card
  · by_cases eq:p=q
    · subst q
      let g := ((upEq same).trans (diagonalDiamond p)).trans (Equiv.optionCongr (dnEq same).symm)
      simpa only [Fintype.card_coe,Fintype.card_option,ite_true,Nat.add_comm] using Fintype.card_congr g
    · let g := ((upEq same).trans (offDiagonalDiamond same eq)).trans (dnEq same).symm
      simpa only [Fintype.card_coe,ite_eq_right eq,zero_add] using Fintype.card_congr g
  · have neq:p≠q:=fun eq=>same (congrArg YoungDiagram.card eq)
    have U : commonUp p q=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro z hz
      simp only [commonUp,mem_filter,mem_up,mem_down] at hz
      omega
    have D : commonDn p q=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro z hz
      simp only [commonDn,mem_filter,mem_up,mem_down] at hz
      omega
    simp [U,D,neq]

def atom (p:YoungDiagram) : Vec := Finsupp.single p 1
def collect (S:Finset YoungDiagram) : Vec := S.sum atom
def branchOp (A:YoungDiagram→Finset YoungDiagram) : Vec→ₗ[ℕ]Vec :=
  Finsupp.linearCombination ℕ fun p=>collect (A p)

lemma collect_apply (s : Finset YoungDiagram) (q : YoungDiagram) :
    collect s q=if q∈s then 1 else 0 := by
  simp [collect,atom,Finsupp.finsetSum_apply,Finsupp.single_apply,eq_comm]

lemma branch_atom (A : YoungDiagram→Finset YoungDiagram) (p:YoungDiagram) :
    branchOp A (atom p)=collect (A p) := by simp [branchOp,atom]

lemma twice_eval (A B : YoungDiagram→Finset YoungDiagram) (p q : YoungDiagram) :
    branchOp A (branchOp B (atom p)) q=((B p).filter fun w=>q∈A w).card := by
  rw [branch_atom,collect,map_sum,Finsupp.finsetSum_apply]
  simp only [branch_atom,collect_apply,Finset.sum_boole,Nat.cast_id]

def U : Vec→ₗ[ℕ]Vec := branchOp upNeighbors
def D : Vec→ₗ[ℕ]Vec := branchOp downNeighbors

theorem young_differential (v:Vec) : D (U v)=v+U (D v) := by
  have E : D.comp U = LinearMap.id + U.comp D := by
    apply Finsupp.lhom_ext;intro p n
    have one : D (U (atom p))=atom p+U (D (atom p)) := by
      ext q
      change branchOp downNeighbors (branchOp upNeighbors (atom p)) q=
        Finsupp.single p 1 q + branchOp upNeighbors (branchOp downNeighbors (atom p)) q
      rw [twice_eval,twice_eval,Finsupp.single_apply]
      exact path_commutator p q
    have s : Finsupp.single p n=n • atom p := by simp [atom,Finsupp.smul_single]
    rw [s]
    simpa only [map_nsmul,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply] using
      congrArg (n • ·) one
  exact LinearMap.congr_fun E v

#print axioms path_commutator
#print axioms young_differential
end
end KiwiLean.S0047.CriticalHook.YoungGraph
