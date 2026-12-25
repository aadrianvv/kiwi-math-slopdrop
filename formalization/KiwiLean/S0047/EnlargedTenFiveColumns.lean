import KiwiLean.S0047.EnlargedTenWideCuts

/-! A five-column prefix suffices when the next column has height at
most five. If the first reserve costs room in the fourth cut, the
entire prefix has at most thirty cells, increasing the tail budget. -/
namespace KiwiLean.S0047.TenWide
open ShortTail Greedy Adaptive Marked TwelveResidual Finset

private theorem pair_loss : ∀ (xs : List ℕ) (u : ℕ),
    xs.Pairwise (· ≥ ·) → (∀ i ∈ xs, i ≤ 5) → waste xs (pairs xs u) 3 ≤ 2
  | [],_,_,_ => by change 0 ≤ 2;decide
  | [_],_,_,_ => by change 0 ≤ 2;decide
  | a::b::xs,u,ord,cap => by
    let v := min (min 4 b) u
    have A := cap a (by simp)
    have B := cap b (by simp)
    have C := (List.pairwise_cons.mp ord.of_cons).1
    change cell a v 3+(cell b v 3+waste xs (pairs xs (u-v)) 3) ≤ 2
    by_cases large : 2 ≤ v
    · have H := pair_loss xs (u-v) ord.of_cons.of_cons (fun i hi => (C i hi).trans B)
      unfold cell
      split <;> omega
    by_cases done : u ≤ v
    · rw [Nat.sub_eq_zero_of_le done,pairs_zero]
      unfold cell;split <;> omega
    have small : b ≤ 1 := by unfold v at *;omega
    rw [waste_vanish xs _ 1 3 (fun i hi => (C i hi).trans small) (by decide)]
    unfold cell;split <;> omega

theorem five_loaded {xs : List ℕ} {r : ℕ} (ru : r ≤ 17)
    (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ 5) (mass : 37 ≤ xs.sum) :
    Loaded xs r 5 := by
  have E := clipped_rate xs cap
  change 4*xs.sum ≤ 5*(xs.map (min 4)).sum at E
  have C : ∀ i ∈ xs.map (min 4), i ≤ 4 := by
    intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _
  by_cases odd : r%2 = 1
  · obtain ⟨F,L⟩ := loose_load xs r (by omega)
    refine ⟨_,F,L,F.bounded C,Or.inl odd,?_⟩
    intro t
    by_cases small : t ≤ 3
    · have W := loose_waste xs r 5 t cap
      interval_cases t <;> simp [wasteBound,tailWaste,odd] at * <;> omega
    rw [waste_vanish xs _ 5 t cap (by omega)]
    exact Nat.zero_le _
  have ev : r%2 = 0 := by omega
  have D := alternate_enough (xs.map (min 4)) 4 (ord.map (min 4) (fun _ _ h => by omega)) C
  have R : 2*(r/2) = r := by omega
  obtain ⟨F,L,P⟩ := pairs_load xs (r/2) ord (by omega)
  refine ⟨_,F,L.trans R,F.bounded C,Or.inr P,?_⟩
  intro t
  by_cases small : t ≤ 2
  · have W := paired_waste xs (r/2) 5 t ord cap
    rw [R] at W
    simpa [wasteBound,tailWaste,ev,show t ≠ 4 by omega,show t ≠ 3 by omega,
      show t+1 < 5 by omega] using W
  by_cases three : t = 3
  · subst t
    exact (pair_loss xs _ ord cap).trans (by decide : 2 ≤ 4)
  rw [waste_vanish xs _ 5 t cap (by omega)]
  exact Nat.zero_le _

private def lower (r q t : ℕ) :=
  min t (q-2) + 3*t +
  min (t + concentrated q t (42-r-r%2*5))
      (min t 1 + concentrated q t (max 42 (25+2*r)-r-r%2*5))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 13, ∀ t : Fin 5, ∀ j : Fin 2,
    let r := i.val+5
    let ds := Demand.palette 10 8 r
    wasteBound r 5 t + bound ds ds t ≤ ds.sum ∧ bound ds ds t ≤ lower r (j.val+4) t := by
  decide +kernel

theorem five_cuts {a b q r B : ℕ} {mid xs ys : List ℕ}
    (rp : 5 ≤ r) (ru : r ≤ 17) (ap : 4 ≤ a) (qp : 4 ≤ q) (qu : q ≤ 5) (bp : q ≤ b) (len : mid.length = 3)
    (floor : ∀ i ∈ mid, 4 ≤ i)
    (W : ∀ t, waste xs ys t ≤ wasteBound r 5 t)
    (cap : ∀ i ∈ remain xs ys, i ≤ q)
    (mass : 42-r-r%2*5 ≤ (remain xs ys).sum)
    (extra : a ≤ 6 → 25+2*r-r-r%2*5 ≤ (remain xs ys).sum)
    (total : B+(Demand.palette 10 8 r).sum =
      ((a-3)::(b-2)::mid).sum+(remain xs ys).sum) :
    allCuts (Demand.palette 10 8 r) ((a-3)::(b-2)::mid) xs ys (remain xs ys) B := by
  let ds := Demand.palette 10 8 r
  have size (T : Finset (Fin ds.length)) : T.card ≤ 4 :=
    T.card_le_univ.trans (by simp [ds,Demand.palette,Demand.middle,Demand.four])
  have check (T : Finset (Fin ds.length)) :
      wasteBound r 5 T.card + bound ds ds T.card ≤ ds.sum ∧
        bound ds ds T.card ≤ lower r q T.card := by
    have H := size T
    have K := table ⟨r-5,by omega⟩ ⟨T.card,by omega⟩ ⟨q-4,by omega⟩
    simpa only [Nat.sub_add_cancel rp,Nat.sub_add_cancel qp] using K
  refine ⟨?_,total,?_⟩
  · intro T
    have I := (check T).1
    have L := sum_bound (Demand.palette 10 8 r) (Demand.palette 10 8 r) T
    have G := T.sum_add_sum_compl (Demand.palette 10 8 r).get
    rw [Demand.palette_as_fin] at G
    have Z := W T.card
    unfold ds at I
    omega
  intro T
  apply (sum_bound ds ds T).trans
  apply (check T).2.trans
  have H := size T
  have F := floor_clip_eq mid (fun i hi => H.trans (floor i hi))
  simp only [lower,List.map_append,List.sum_append,List.map_cons,List.sum_cons,F,len]
  by_cases small : a ≤ 6
  · have X := extra small
    have M := clipped_area_bound (remain xs ys) (by omega : 0 < q) (by omega : T.card ≤ q)
      cap (by omega : max 42 (25+2*r)-r-r%2*5 ≤ (remain xs ys).sum)
    omega
  · have M := clipped_area_bound (remain xs ys) (by omega : 0 < q) (by omega : T.card ≤ q) cap mass
    omega

#print axioms five_loaded
#print axioms five_cuts
end KiwiLean.S0047.TenWide
