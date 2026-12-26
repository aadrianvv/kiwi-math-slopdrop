import KiwiLean.S0047.FiniteTwistScheme

/-! A rank check for a whole family of targets with a prescribed row
prefix. Only the remaining area and the largest possible remaining
part enter the lower bound. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Twist Finset
set_option maxHeartbeats 1500000

def reserve : ℕ → List ℕ → List ℕ
  | _,[] => []
  | 0,j::l => j::reserve 0 l
  | r+1,j::l => (j-1)::reserve r l

def clipped (l : List ℕ) (t : ℕ) := (l.map (min t)).sum

theorem reserve_eq (xs : List ℕ) (t r : ℕ) :
    (∑j : Fin xs.length, min t (xs.get j-slimShort r j)) = clipped (reserve r xs) t := by
  induction xs generalizing r with
  | nil => simp [clipped,reserve]
  | cons i l ih =>
    change (∑j : Fin (l.length+1), min t ((i::l).get j-slimShort r j)) = _
    rw [Fin.sum_univ_succ]
    cases r with
    | zero =>
      rw [reserve]
      change _ = min t i + clipped (reserve 0 l) t
      rw [←ih]
      simp [slimShort]
    | succ r =>
      rw [reserve]
      change _ = min t (i-1) + clipped (reserve r l) t
      rw [←ih]
      simp [slimShort]

theorem reserve_append {xs : List ℕ} (ys : List ℕ) {r : ℕ} (fit : r ≤ xs.length) :
    reserve r (xs++ys) = reserve r xs ++ ys := by
  induction xs generalizing r with
  | nil =>
    have : r = 0 := by simpa using fit
    subst r
    simp only [reserve,List.nil_append]
    induction ys with
    | nil => rfl
    | cons i l ih => simp only [reserve,ih]
  | cons i l ih =>
    cases r <;> simp only [List.cons_append,reserve]
    · rw [ih (Nat.zero_le _)]
    rw [ih (by simpa using fit)]

def rankCheck (ds : List ℕ) (r n cap : ℕ) : List ℕ → Bool
  | x::y::xs =>
    decide (0 < cap ∧ r ≤ xs.length) &&
    (List.range x).all fun t => decide (exactCutBound ds t ≤
      min t (x-slimA x)+min t (y-slimB x)+clipped (reserve r xs) t+concentrated cap (min t cap) n)
  | _ => false

theorem rank_sound {s : Scheme} (valid : s.Valid) {n cap : ℕ}
    {pref ys : List ℕ} {μ : YoungDiagram}
    (area : μ.card = s.index.val+10) (height : 7 ≤ μ.colLen 0) (wide : 3 ≤ μ.rowLen 0)
    (rows : μ.rowLens = pref++ys) (size : ys.sum = n) (bound : ∀ i ∈ ys, i ≤ cap)
    (pass : rankCheck s.split.ds s.split.extra.sum n cap pref = true) :
    Both (finiteSource s.index) μ := by
  match pref with
  | [] => contradiction
  | [_] => contradiction
  | x::y::xs =>
    have X : μ.rowLen 0 = x := by rw [←readRow_rowLens,rows];rfl
    rw [X] at wide
    rw [rankCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
    obtain ⟨⟨pos,fit⟩,ok⟩ := pass
    apply s.signed valid area height (by omega)
    rw [rows,List.cons_append,List.cons_append,Scheme.Hit,Scheme.useAt,ite_eq_right (by omega : x ≠ 2)]
    right
    right
    intro t ht
    have H := of_decide_eq_true (ok t ht)
    have clip := clipped_finset (univ : Finset (Fin ys.length)) ys.get pos (min_le_right t cap)
      (fun j _=>bound _ (ys.get_mem j))
      (by rw [Demand.sum_get,size] : n ≤ ∑ j,ys.get j)
    have cut : concentrated cap (min t cap) n ≤ clipped ys t := by
      rw [show clipped ys t = ∑j : Fin ys.length,min t (ys.get j) by
        rw [←List.sum_ofFn]
        exact congrArg List.sum (List.ofFn_getElem_eq_map ys (min t)).symm]
      refine clip.trans (le_of_eq ?_)
      apply sum_congr rfl
      intro j _
      rw [min_assoc,min_eq_right (bound _ (ys.get_mem j))]
    rw [reserve_eq,reserve_append ys fit]
    unfold clipped at H cut ⊢
    rw [List.map_append,List.sum_append]
    omega

#print axioms rank_sound
end
end KiwiLean.S0047.FiniteCore.Prefix
