import KiwiLean.R412.SearchTapeClockPath

/-! Uniform cost of an actual cell path, including equality, both levels of
coordinate lookup, the bounded chronological vertex tables, and summing
the selected edge words. The proof does not assume metricity or pass status. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {X : Type} [DecidableEq X] {m : ℕ}

private theorem picked_length (links : X→X→List (Fin m)) (direct : X→X→Fin m)
    (x : Point m) (u v : X) (old : Bellman.Table X m) (n : ℕ) (h0 : 1≤n)
    (H : ∀p∈old,p.2.length<n) : (Bellman.line links direct x u v old).length≤n := by
  let d:=if u=v then [] else [direct u v]
  let a:=Bellman.options links u old
  have P:=(Bellman.pick_spec x d a).1
  change (Bellman.pick x d a).length≤n
  rw [List.mem_cons] at P
  rcases P with E|E
  · rw [E];dsimp only [d];split <;>simp [h0]
  have F:=(Bellman.mem_options links).mp E
  obtain ⟨b,r,j,br,_,ev⟩:=F
  rw [ev];exact H (b,r) br

def wholePathBill (m n l c s : ℕ) :=
  (2+(n-1)*bellmanFee m n l c s n)+lineFee m (max 1 n) l c s n+
    onePathBill m s n+2*n+5

theorem pathMeter_work (eq : X→X→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v)
    (links : X→X→List (Fin m)×ℕ) (direct : X→X→Fin m×ℕ) (x : TapeRow m) (ok : x.ok)
    (xs : List X) (u v : X) (s L C : ℕ) (hs : ∀i,Short s (x.point i)) (ne : 1≤xs.length)
    (lk : ∀i j,(links i j).1.length≤L ∧ (links i j).2≤C)
    (dc : ∀i j,(direct i j).2≤C) (ec : ∀i j,(eq i j).2≤C) :
    (pathMeter eq links direct x xs u v).2≤wholePathBill m xs.length L C s ∧
    (pathMeter eq links direct x xs u v).1.width≤pathWidth s xs.length := by
  let n:=xs.length;let t:=vertexTable eq links direct x xs v (n-1);let p:=lineMeter eq links direct x u v t.1
  have R : t.1=Bellman.table (fun a b=>(links a b).1) (fun a b=>(direct a b).1) x.point xs v (n-1) :=
    vertexTable_value eq E _ _ _ ok _ _ _
  have B : t.1.length≤max 1 n := R ▸ Bellman.table_length_le _ _ _ _ _ _
  have depth (z) (hz:z∈t.1) : z.2.length<n := by
    rw [R] at hz
    exact (all_path_lengths _ _ _ _ _ _ z hz).trans_lt (by dsimp only [n];omega)
  have length : p.1.length≤n := by
    change (lineMeter _ _ _ _ _ _ _).1.length≤_
    rw [lineMeter_value eq E _ _ _ ok]
    exact picked_length _ _ _ _ _ _ _ ne depth
  have tc : t.2≤2+(n-1)*bellmanFee m n L C s n := vertexTable_work eq E _ _ _ ok s hs xs v L C n (n-1)
    (Nat.sub_le ..) lk dc ec
  have lc : p.2≤lineFee m (max 1 n) L C s n := lineMeter_work eq _ _ x ok s hs u v t.1 _ _ _ _ B ne depth lk dc ec
  have ac : (pathTotal x p.1).2≤onePathBill m s n := (pathTotal_work x ok hs _ length).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ length) 2)
  have S:=pathTotal_spec x ok p.1
  refine ⟨?_,S.1.2 _ (S.2 ▸ path_window x.point hs p.1 length)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add tc lc) ac) _) 5

#print axioms pathMeter_work
end KiwiLean.R412.BitWork
