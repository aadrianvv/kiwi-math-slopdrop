import KiwiLean.S0047.FiniteFastCharacter

/-! The search below a fixed starting row is a single pass over the
remaining row list. The endpoint test is unchanged. -/
namespace KiwiLean.S0047

private def rimLine (F : List ℕ → ℤ) (u : List ℕ) (k a : ℕ) :
    ℕ → List ℕ → ℕ → ℤ
  | _, [], _ => 0
  | b, y::ys, x =>
    (if k + ys.headD 0 ≤ x ∧ x < k+y then
      (-1:ℤ)^(b-a) * F (stripRowsAt u k a b) else 0) +
      rimLine F u k a (b+1) ys (x+1)

private def rimTerm (F : List ℕ → ℤ) (u : List ℕ) (k a b : ℕ) : ℤ :=
  if rimEndpoint u k a b then (-1:ℤ)^(b-a) * F (stripRowsAt u k a b) else 0

private theorem rimLine_eq (F : List ℕ → ℤ) (u : List ℕ) (k a b : ℕ)
    (ys : List ℕ) (lower : a ≤ b) (E : u.drop b = ys) :
    rimLine F u k a b ys (readRow u a + (b-a)) =
      ((List.range' b ys.length).map (rimTerm F u k a)).sum := by
  induction ys generalizing b with
  | nil => simp [rimLine]
  | cons y ys ih =>
    have step : u.drop (b+1) = ys := by rw [←List.drop_drop,E];rfl
    have read (j : ℕ) : readRow u j = (u.drop j).headD 0 := by
      simp [readRow,List.headD_eq_head?_getD]
    have same : readRow u a + (b-a) + 1 = readRow u a + (b+1-a) := by omega
    rw [rimLine,same,ih (b+1) (by omega) step,List.length_cons,List.range'_succ,List.map_cons,List.sum_cons]
    simp only [rimTerm,rimEndpoint,lower,true_and,read b,read (b+1),E,step,List.headD_cons]

def scanRim (F : List ℕ → ℤ) (u : List ℕ) (k : ℕ) : ℤ :=
  ((List.range u.length).map fun a => rimLine F u k a a (u.drop a) (readRow u a)).sum

theorem scanRim_eq (F : List ℕ → ℤ) (u : List ℕ) (k : ℕ) :
    scanRim F u k = listRim F u k := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have H := List.mem_range.mp ha
  have E := rimLine_eq F u k a a (u.drop a) le_rfl rfl
  simp only [List.length_drop,Nat.sub_self,Nat.add_zero] at E
  have split : List.range u.length = List.range a ++ List.range' a (u.length-a) := by
    rw [List.range'_eq_map_range,←List.range_add,Nat.add_sub_of_le H.le]
  have zero : ((List.range a).map (rimTerm F u k a)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    simp [rimTerm,rimEndpoint,not_le.mpr (List.mem_range.mp hb)]
  change _ = ((List.range u.length).map (rimTerm F u k a)).sum
  rw [E,split,List.map_append,List.sum_append,zero,zero_add]

#print axioms scanRim_eq
end KiwiLean.S0047
