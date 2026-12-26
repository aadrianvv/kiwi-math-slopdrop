import KiwiLean.S0047.Middle27SingleArithmetic

/-! Avoid kernel enumeration of all row-list equalities: enough fuel makes
the recurrence stationary, and its maximum-part branch splits off directly. -/
namespace KiwiLean.S0047.Middle27Single

theorem fuel_enough (t u n k : ℕ) (ht:n+k≤t) (hu:n+k≤u) :
    rowsFuel t n k=rowsFuel u n k := by
  induction t generalizing n k u with
  | zero =>
    have hn:n=0:=by omega
    subst n
    cases u <;> rfl
  | succ t ih =>
    cases n with
    | zero => cases u <;> rfl
    | succ n =>
      cases u with
      | zero=>omega
      | succ u=>
        cases k with
        | zero=>rfl
        | succ k=>
          simp only [rowsFuel]
          rw [ih u (n+1) k (by omega) (by omega)]
          split_ifs with h
          · rw [ih u (n-k) (k+1) (by omega) (by omega)]
          · rfl

theorem max_step (k : ℕ) (hk:k<27) :
    rowsFuel 54 27 (k+1)=rowsFuel 54 27 k ++ range27 (k+1) := by
  change rowsFuel 53 27 k ++
    (if k≤26 then (rowsFuel 53 (26-k) (k+1)).map (fun p=>(k+1)::p) else []) = _
  rw [ite_eq_left (by omega : k≤26),range27,
    show 27-(k+1)=26-k by omega,
    fuel_enough 53 54 27 k (by omega) (by omega),
    fuel_enough 53 54 (26-k) (k+1) (by omega) (by omega)]

theorem full_split :
    rowsFuel 54 27 27 = range27 1 ++ range27 2 ++ range27 3 ++ range27 4 ++ range27 5 ++ range27 6 ++ range27 7 ++ range27 8 ++ range27 9 ++ range27 10 ++ range27 11 ++ range27 12 ++ range27 13 ++ range27 14 ++ range27 15 ++ range27 16 ++ range27 17 ++ range27 18 ++ range27 19 ++ range27 20 ++ range27 21 ++ range27 22 ++ range27 23 ++ range27 24 ++ range27 25 ++ range27 26 ++ range27 27 := by
  have P0 : rowsFuel 54 27 0=[]:=rfl
  have P1 : rowsFuel 54 27 1 = rowsFuel 54 27 0 ++ range27 1 := max_step 0 (by decide)
  have P2 : rowsFuel 54 27 2 = rowsFuel 54 27 1 ++ range27 2 := max_step 1 (by decide)
  have P3 : rowsFuel 54 27 3 = rowsFuel 54 27 2 ++ range27 3 := max_step 2 (by decide)
  have P4 : rowsFuel 54 27 4 = rowsFuel 54 27 3 ++ range27 4 := max_step 3 (by decide)
  have P5 : rowsFuel 54 27 5 = rowsFuel 54 27 4 ++ range27 5 := max_step 4 (by decide)
  have P6 : rowsFuel 54 27 6 = rowsFuel 54 27 5 ++ range27 6 := max_step 5 (by decide)
  have P7 : rowsFuel 54 27 7 = rowsFuel 54 27 6 ++ range27 7 := max_step 6 (by decide)
  have P8 : rowsFuel 54 27 8 = rowsFuel 54 27 7 ++ range27 8 := max_step 7 (by decide)
  have P9 : rowsFuel 54 27 9 = rowsFuel 54 27 8 ++ range27 9 := max_step 8 (by decide)
  have P10 : rowsFuel 54 27 10 = rowsFuel 54 27 9 ++ range27 10 := max_step 9 (by decide)
  have P11 : rowsFuel 54 27 11 = rowsFuel 54 27 10 ++ range27 11 := max_step 10 (by decide)
  have P12 : rowsFuel 54 27 12 = rowsFuel 54 27 11 ++ range27 12 := max_step 11 (by decide)
  have P13 : rowsFuel 54 27 13 = rowsFuel 54 27 12 ++ range27 13 := max_step 12 (by decide)
  have P14 : rowsFuel 54 27 14 = rowsFuel 54 27 13 ++ range27 14 := max_step 13 (by decide)
  have P15 : rowsFuel 54 27 15 = rowsFuel 54 27 14 ++ range27 15 := max_step 14 (by decide)
  have P16 : rowsFuel 54 27 16 = rowsFuel 54 27 15 ++ range27 16 := max_step 15 (by decide)
  have P17 : rowsFuel 54 27 17 = rowsFuel 54 27 16 ++ range27 17 := max_step 16 (by decide)
  have P18 : rowsFuel 54 27 18 = rowsFuel 54 27 17 ++ range27 18 := max_step 17 (by decide)
  have P19 : rowsFuel 54 27 19 = rowsFuel 54 27 18 ++ range27 19 := max_step 18 (by decide)
  have P20 : rowsFuel 54 27 20 = rowsFuel 54 27 19 ++ range27 20 := max_step 19 (by decide)
  have P21 : rowsFuel 54 27 21 = rowsFuel 54 27 20 ++ range27 21 := max_step 20 (by decide)
  have P22 : rowsFuel 54 27 22 = rowsFuel 54 27 21 ++ range27 22 := max_step 21 (by decide)
  have P23 : rowsFuel 54 27 23 = rowsFuel 54 27 22 ++ range27 23 := max_step 22 (by decide)
  have P24 : rowsFuel 54 27 24 = rowsFuel 54 27 23 ++ range27 24 := max_step 23 (by decide)
  have P25 : rowsFuel 54 27 25 = rowsFuel 54 27 24 ++ range27 25 := max_step 24 (by decide)
  have P26 : rowsFuel 54 27 26 = rowsFuel 54 27 25 ++ range27 26 := max_step 25 (by decide)
  have P27 : rowsFuel 54 27 27 = rowsFuel 54 27 26 ++ range27 27 := max_step 26 (by decide)
  simp only [P27, P26, P25, P24, P23, P22, P21, P20, P19, P18, P17, P16, P15, P14, P13, P12, P11, P10, P9, P8, P7, P6, P5, P4, P3, P2, P1, P0,List.nil_append,List.append_assoc]

#print axioms full_split
end KiwiLean.S0047.Middle27Single
