import KiwiLean.S0047.RimRows

/-! A structurally recursive, kernel-normalizable evaluator for the largest-part enumeration. -/
namespace KiwiLean.S0047

def rowsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | _+1, _+1, 0 => []
  | t+1, n+1, k+1 =>
      rowsFuel t (n+1) k ++
        (if k≤n then (rowsFuel t (n-k) (k+1)).map (fun p => (k+1)::p) else [])

theorem rowsFuel_sufficient (t n k : ℕ) (h : n+k ≤ t) :
    rowsFuel t n k = partitionRows n k := by
  induction t generalizing n k with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [rowsFuel,partitionRows]
  | succ t ih =>
    cases n with
    | zero => simp [rowsFuel,partitionRows]
    | succ n =>
      cases k with
      | zero => simp [rowsFuel,partitionRows]
      | succ k =>
        rw [rowsFuel, partitionRows, ih (n+1) k (by omega)]
        split_ifs with hk
        · rw [ih (n-k) (k+1) (by omega)]
        · rfl

def quickPartitionRows (n k : ℕ) := rowsFuel (n+k) n k

theorem quickPartitionRows_eq (n k : ℕ) : quickPartitionRows n k = partitionRows n k :=
  rowsFuel_sufficient _ _ _ le_rfl

def quickMNLayer (F : List ℕ → List ℕ → ℤ) (n : ℕ) : Bool :=
  (quickPartitionRows n n).all fun u => (quickPartitionRows n n).all fun c =>
    match c with
    | [] => F u [] == (if u=[] then 1 else 0)
    | a::xs => F u (a::xs) == ((quickPartitionRows xs.sum xs.sum).map fun v =>
        rowRimWeight u v * F v xs).sum

theorem quickMNLayer_eq (F : List ℕ → List ℕ → ℤ) (n : ℕ) : quickMNLayer F n = mnLayerOK F n := by
  simp only [quickMNLayer,mnLayerOK,quickPartitionRows_eq]
  congr 1

#print axioms quickMNLayer_eq
end KiwiLean.S0047
