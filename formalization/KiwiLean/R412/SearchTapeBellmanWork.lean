import KiwiLean.R412.SearchTapeBellman
/-! Full bit charges for Bellman shortest labels. Complexity is for the
actual breadth-limited path dynamic program, not enumeration of walks.
The input link and direct-coordinate visit costs are retained explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {V : Type} [DecidableEq V] {m : ℕ}

def lineFee (m H L C s k : ℕ) :=
  C+(1+H*(C+5*L+5))+C+(onePathBill m s k+2+(H*L)*pathsBill m s k)+6

omit [DecidableEq V] in
theorem lineMeter_work (eq : V→V→Bool×ℕ) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (ok : x.ok) (s : ℕ) (hx : ∀j,Short s (x.point j))
    (u v : V) (old : Bellman.Table V m) (H L C k : ℕ) (len : old.length≤H) (hk : 1≤k)
    (before : ∀p∈old,p.2.length<k) (lk : ∀u v,(links u v).1.length≤L ∧ (links u v).2≤C)
    (dc : ∀u v,(direct u v).2≤C) (ec : ∀u v,(eq u v).2≤C) :
    (lineMeter eq links direct x u v old).2≤lineFee m H L C s k := by
  let z:=optionsMeter links u old
  let q:=if (eq u v).1 then [] else [(direct u v).1]
  have Q : q.length≤k := by dsimp [q]; split <;> simp [hk]
  have P (p) (hp : p∈z.1) : p.length≤k := by
    rw [show z.1=Bellman.options (fun i j=>(links i j).1) u old from optionsMeter_value ..,Bellman.mem_options] at hp
    obtain ⟨a,r,i,hr,_,rfl⟩:=hp
    exact before (a,r) hr
  have zl : z.1.length≤H*L := by
    rw [show z.1=Bellman.options (fun i j=>(links i j).1) u old from optionsMeter_value ..]
    exact (Bellman.options_length_le _ _ _ (fun a b=>(lk a b).1)).trans (Nat.mul_le_mul_right _ len)
  have Z : z.2≤1+H*(C+5*L+5) := (optionsMeter_work links u old L C lk).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
  have W:= (pathSelect_work x ok hx q z.1 Q P).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (pathsBill m s k) zl) _)
  have D:=dc u v; have E:=ec u v
  change (eq u v).2+z.2+(direct u v).2+(pathSelect x q z.1).2+6≤_
  unfold lineFee; omega

def bellmanFee (m n L C s k : ℕ) := 1+n*((lineFee m (max 1 n) L C s k+2)+3)+3

theorem vertexTable_work (eq : V→V→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (ok : x.ok) (s : ℕ) (hx : ∀j,Short s (x.point j))
    (order : List V) (v : V) (L C B k : ℕ) (hk : k≤B)
    (lk : ∀u v,(links u v).1.length≤L ∧ (links u v).2≤C)
    (dc : ∀u v,(direct u v).2≤C) (ec : ∀u v,(eq u v).2≤C) :
    (vertexTable eq links direct x order v k).2≤2+k*bellmanFee m order.length L C s B := by
  induction k with
  | zero => simp [vertexTable]
  | succ k ih =>
    let t:=vertexTable eq links direct x order v k
    have old := ih (by omega)
    have val := vertexTable_value eq E links direct x ok order v k
    change t.1=_ at val
    have len : t.1.length≤max 1 order.length := val ▸ Bellman.table_length_le _ _ _ order v k
    have before (p) (h : p∈t.1):p.2.length<B := by rw [val] at h; exact (all_path_lengths _ _ _ _ _ k p h).trans_lt (by omega)
    let form (u : V) := let p:=lineMeter eq links direct x u v t.1; ((u,p.1),p.2+2)
    have W:=gather_cost form order (lineFee m (max 1 order.length) L C s B+2)
      (fun u _=>Nat.add_le_add_right (lineMeter_work eq links direct x ok s hx u v t.1 _ L C B len
        (by omega) before lk dc ec) 2)
    change t.2+(gather form order).2+3≤2+(k+1)*bellmanFee m order.length L C s B
    change t.2≤_ at old
    have Cg:(gather form order).2+3≤bellmanFee m order.length L C s B:=Nat.add_le_add_right W 3
    rw [Nat.succ_mul k (bellmanFee m order.length L C s B)];omega

#print axioms vertexTable_work
end KiwiLean.R412.BitWork
