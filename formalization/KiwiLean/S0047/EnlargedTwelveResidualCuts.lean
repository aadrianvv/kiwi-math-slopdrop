import KiwiLean.S0047.EnlargedShortLoads
import KiwiLean.S0047.EnlargedTwelveResidualTiles

/-! The two Hall tests for the exceptional column profiles. For a set
of t colours use an explicit threshold b. The bound by bt plus the
positive parts holds even without any assumption about the supplied
threshold list. -/
namespace KiwiLean.S0047.TwelveResidual
open ShortTail Greedy Finset

def bound (ds thresholds : List ℕ) (t : ℕ) : ℕ :=
  let b := thresholds.getD (t-1) 0
  b*t + (ds.map (· - b)).sum

theorem sum_bound (ds thresholds : List ℕ) (T : Finset (Fin ds.length)) :
    ∑ i ∈ T, ds.get i ≤ bound ds thresholds T.card := by
  let b := thresholds.getD (T.card-1) 0
  have E : (∑ i : Fin ds.length, (ds.get i - b)) = (ds.map (· - b)).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ds (· - b))
  have H : ∑ i ∈ T, (ds.get i - b) ≤ ∑ i : Fin ds.length, (ds.get i - b) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (by intros; omega)
  calc
    _ ≤ ∑ i ∈ T, (b + (ds.get i - b)) := sum_le_sum (by intros; omega)
    _ = b*T.card + ∑ i ∈ T, (ds.get i - b) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm T.card b]
    _ ≤ _ := Nat.add_le_add_left (H.trans_eq E) _

def allCuts (ds top xs ys rem : List ℕ) (B : ℕ) : Prop :=
  (∀ T : Finset (Fin ds.length), waste xs ys T.card ≤ ∑ i ∈ Tᶜ, ds.get i) ∧
  B + ds.sum = top.sum + rem.sum ∧
  ∀ T : Finset (Fin ds.length), (∑ i ∈ T, ds.get i) ≤ ((top ++ rem).map (min T.card)).sum

def checkCuts (ds top xs ys rem : List ℕ) (B : ℕ) : Bool :=
  decide (B + ds.sum = top.sum + rem.sum) &&
    (List.range (ds.length+1)).all fun t =>
      let cap := bound ds (ds.drop 4 ++ ds.take 4) t
      decide (waste xs ys t + cap ≤ ds.sum ∧ cap ≤ ((top ++ rem).map (min t)).sum)

theorem cuts_sound {ds top xs ys rem : List ℕ} {B : ℕ}
    (check : checkCuts ds top xs ys rem B = true) : allCuts ds top xs ys rem B := by
  obtain ⟨mass, checks⟩ := Bool.and_eq_true_iff.mp check
  have both (T : Finset (Fin ds.length)) :
      waste xs ys T.card ≤ ∑ i ∈ Tᶜ, ds.get i ∧
        (∑ i ∈ T, ds.get i) ≤ ((top ++ rem).map (min T.card)).sum := by
    have le : T.card ≤ ds.length := by simpa using T.card_le_univ
    have C := List.all_eq_true.mp checks T.card (List.mem_range.mpr (by omega))
    dsimp only at C
    obtain ⟨D,O⟩ := of_decide_eq_true C
    have H := sum_bound ds (ds.drop 4 ++ ds.take 4) T
    have E : (∑ i ∈ T, ds.get i) + (∑ i ∈ Tᶜ, ds.get i) = ds.sum := by
      rw [T.sum_add_sum_compl ds.get, ← List.sum_ofFn, List.ofFn_get]
    exact ⟨by omega,H.trans O⟩
  exact ⟨fun T => (both T).1, of_decide_eq_true mass, fun T => (both T).2⟩

#print axioms cuts_sound
end KiwiLean.S0047.TwelveResidual
