import KiwiLean.S0047.Middle27SparseCatalogue
/-! Exact sizes of the complete and sparse row lists (not a success flag). -/
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def countFuel : ℕ→ℕ→ℕ→ℕ
  | _,0,_=>1
  | 0,_+1,_=>0
  | _+1,_+1,0=>0
  | t+1,n+1,k+1 => countFuel t (n+1) k + if k≤n then countFuel t (n-k) (k+1) else 0

theorem length_rows (t n k : ℕ) : (Middle27Single.rowsFuel t n k).length=countFuel t n k := by
  induction t generalizing n k with
  | zero=>cases n <;> rfl
  | succ t ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      cases k with
      | zero=>rfl
      | succ k=>
        rw [Middle27Single.rowsFuel,countFuel,List.length_append,ih]
        split_ifs <;> simp only [List.length_map,ih,List.length_nil]

theorem original_count : (Middle27Single.rowsFuel 54 27 27).length=3010 := by
  rw [length_rows];decide +kernel

theorem retained_count : ((Middle27Single.rowsFuel 54 27 27).filter want).length=336 := by
  rw [selected_exact];decide +kernel

#print axioms original_count
#print axioms retained_count
end KiwiLean.S0047.Middle27Sparse
