import KiwiLean.R412.SearchTapeHomogeneous
import KiwiLean.R412.SearchTapeScanBudget

/-! Complete physical Boolean decision from a double-indexed array of
signed rational bit strings, including its initial matrix, grid, stable
row ordering and bounded depth. No LP answer or true shape is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
open Adaptive.ExactLP (Row)
variable {ι : Type} {m : ℕ}

def HoldsRows (P : System ι m) (l : List (ι×Inequality m)) :=
  ∀p∈l,p.2.rhs.read=P.rhs p.1 ∧ p.2.row.point=P.row p.1 ∧ p.2.rhs.valid

def homogeneous (ps : List (ι×Inequality m)) (N s : ℕ) :=
  let u:=marginWord (s+2+(m+1)); let v:=marginWord (ExactLP.slackBits m N s+1)
  let a:=gather (fun p=>let z:=mainMatrixRow u v p.2; (((Sum.inl p.1 : Row ι m),z.1),z.2+2)) ps
  let record (neg : Bool) (k : Fin (m+1)) :=
    let z:=auxMatrixRow u neg k
    (((if neg then Sum.inr (Sum.inr k) else Sum.inr (Sum.inl k) : Row ι m),z.1),z.2+3)
  let inds:=List.finRange (m+1)
  let b:=gather (record false) inds
  let c:=gather (record true) inds
  (a.1++(b.1++c.1),a.2+b.2+c.2+ps.length+(m+2)^2+
    (s+2+(m+1))+(ExactLP.slackBits m N s+1)+12)

theorem homogeneous_names (ps : List (ι×Inequality m)) (N s : ℕ) :
    (homogeneous ps N s).1.map Prod.fst=ExactLP.rows (ps.map Prod.fst) m := by
  simp [homogeneous,ExactLP.rows,gather_rows,List.map_append,List.map_map,Function.comp_def]

theorem homogeneous_aligned [Fintype ι] (P : System ι m) (ps : List (ι×Inequality m))
    (h : HoldsRows P ps) (s : ℕ) :
    AlignedRows (ExactLP.matrix P s) (homogeneous ps (Fintype.card ι) s).1 := by
  intro t ht
  simp only [homogeneous,gather_rows,List.mem_append,List.mem_map] at ht
  rcases ht with ⟨p,hp,rfl⟩|⟨k,_,rfl⟩|⟨k,_,rfl⟩
  · have H:=h p hp; exact ⟨mainMatrixRow_value P p.1 s p.2 H.1 H.2.1 H.2.2,emitScaled_ok _ _⟩
  · exact ⟨auxMatrixRow_value P s k false,emitScaled_ok _ _⟩
  · exact ⟨auxMatrixRow_value P s k true,emitScaled_ok _ _⟩

def digitalDecision (eq : Row ι m→Row ι m→Bool×ℕ) (ps : List (ι×Inequality m)) (N s : ℕ) :=
  let r:=homogeneous ps N s
  let L:=ExactLP.budget m N s
  let R:=ExactLP.rowCount m N
  let K:=rounds R L
  let d:=emitSmall (grid (m+1) K)
  let v:=tapeScan eq (passes R K) L d.1 K r.1
  (v.1,r.2+d.2+v.2+8)

theorem digitalDecision_read [Fintype ι] [DecidableEq ι] (P : System ι m)
    (ps : List (ι×Inequality m)) (h : HoldsRows P ps)
    (eq : Row ι m→Row ι m→Bool×ℕ) (e : ∀u v,(eq u v).1=true ↔ u=v) (s : ℕ) :
    (digitalDecision eq ps (Fintype.card ι) s).1=ExactLP.decision P (ps.map Prod.fst) s := by
  let N:=Fintype.card ι
  let L:=ExactLP.budget m N s
  let K:=rounds (ExactLP.rowCount m N) L
  let d:=emitSmall (grid (m+1) K)
  have D:=tapeScan_read eq e L K d.1 (emitSmall_number _) K _ _
    (homogeneous_aligned P ps h s)
  rw [homogeneous_names,ExactLP.card_rows] at D
  simpa only [digitalDecision,ExactLP.decision,strictLP,ExactLP.card_rows,L,K,N,d] using D

#print axioms digitalDecision_read
end KiwiLean.R412.BitWork
