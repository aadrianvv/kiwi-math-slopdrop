import KiwiLean.S0047.EnlargedTenWideWaste
import KiwiLean.S0047.EnlargedMediumPack
import KiwiLean.S0047.EnlargedTwelveResidualCuts
import KiwiLean.S0047.EnlargedAdaptiveCapacity
import KiwiLean.S0047.EnlargedAdaptiveClippedArea
import KiwiLean.S0047.EnlargedAdaptiveOrdinaryCuts

/-! When a one-row band cannot fit its extra pairs, its actual
eight-column capacity also bounds the overflow above every Hall cut.
This avoids a uniform pivot bound on a possibly very tall first column. -/
namespace KiwiLean.S0047.TenWide
open ShortTail Greedy Adaptive Marked TwelveResidual Finset

private def overflow (r q t : ℕ) :=
  if t < 4 then 2*r-2 else if q < 3 then 2*r-4 else 2*r-14

private def lower (r q t : ℕ) :=
  min t (q-3)+min t (q-2)+6*t+concentrated q t (36-r-r%2*q)

private theorem loss (xs : List ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (xs.map (·-t)).sum ≤ 2*roomAt 1 xs := by
  induction xs with
  | nil => simp [roomAt]
  | cons a xs ih =>
    change a-t+(xs.map (·-t)).sum ≤ 2*((a-1)/2+roomAt 1 xs)
    omega

private theorem loss_four (xs : List ℕ) :
    (xs.map (·-4)).sum ≤ 2*roomAt 1 xs-2 := by
  induction xs with
  | nil => simp [roomAt]
  | cons a xs ih =>
    change a-4+(xs.map (·-4)).sum ≤ 2*((a-1)/2+roomAt 1 xs)-2
    omega

private theorem loss_mid (xs : List ℕ) (H : ∀ i ∈ xs, 3 ≤ i) :
    (xs.map (·-4)).sum+2*xs.length ≤ 2*roomAt 1 xs := by
  induction xs with
  | nil => simp [roomAt]
  | cons a xs ih =>
    have A := H a (by simp)
    have I := ih (fun i hi => H i (by simp [hi]))
    change a-4+(xs.map (·-4)).sum + 2*(xs.length+1) ≤ 2*((a-1)/2+roomAt 1 xs)
    omega

private theorem actual_overflow {a b q t r : ℕ} {mid : List ℕ} (qp : 0 < q)
    (len : mid.length = 6) (floor : ∀ i ∈ mid, q ≤ i) (qt : q < t) (tu : t ≤ 4)
    (room : roomAt 1 (a::b::mid) < r) :
    ((a::b::mid).map (·-t)).sum ≤ overflow r q t := by
  unfold overflow
  split
  · have := loss (a::b::mid) (by omega : 2 ≤ t);omega
  have E : t = 4 := by omega
  subst t
  split
  · have := loss_four (a::b::mid);omega
  have M := loss_mid mid (fun i hi => (show 3 ≤ q by omega).trans (floor i hi))
  change (a-1)/2+((b-1)/2+roomAt 1 mid) < r at room
  change a-4+(b-4+(mid.map (·-4)).sum) ≤ _
  omega

private def tests (r q t : ℕ) : Prop :=
  let ds := Demand.palette 10 8 r
  let P := bound ds ds t
  P+wasteBound r q t ≤ ds.sum ∧ (t ≤ q → P ≤ lower r q t) ∧
    (q < t → P+overflow r q t ≤ 31+r%2-r%2*q+ds.sum)

private instance (r q t : ℕ) : Decidable (tests r q t) := by unfold tests;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ r : Fin 13, ∀ q : Fin 6, ∀ t : Fin 5,
    8*(q.val+1) ≤ 2*(r.val+5)+19 → tests (r.val+5) (q.val+1) t.val := by
  decide +kernel

theorem wide_cuts {a b q r B : ℕ} {mid xs ys : List ℕ}
    (rp : 5 ≤ r) (ru : r ≤ 17) (qp : 0 < q) (S : 8*q ≤ 2*r+19)
    (A : q ≤ a+3) (C : q ≤ b+2) (len : mid.length = 6) (floor : ∀ i ∈ mid, q ≤ i)
    (room : roomAt 1 (a::b::mid) < r) (paid : 31+r%2-r%2*q ≤ B)
    (wasteCap : ∀ t, waste xs ys t ≤ wasteBound r q t)
    (cap : ∀ i ∈ remain xs ys, i ≤ q) (mass : 36-r-r%2*q ≤ (remain xs ys).sum)
    (total : B+(Demand.palette 10 8 r).sum = (a::b::mid).sum+(remain xs ys).sum) :
    allCuts (Demand.palette 10 8 r) (a::b::mid) xs ys (remain xs ys) B := by
  let ds := Demand.palette 10 8 r
  have check (T : Finset (Fin ds.length)) : tests r q T.card := by
    have H : T.card ≤ 4 := T.card_le_univ.trans (by simp [ds,Demand.palette,Demand.middle,Demand.four])
    have K := table ⟨r-5,by omega⟩ ⟨q-1,by omega⟩ ⟨T.card,by omega⟩
    simp only [Nat.sub_add_cancel rp,Nat.sub_add_cancel qp] at K
    exact K S
  refine ⟨?_,total,?_⟩
  · intro T
    have I := (check T).1
    have L := sum_bound (Demand.palette 10 8 r) (Demand.palette 10 8 r) T
    have G := T.sum_add_sum_compl (Demand.palette 10 8 r).get
    rw [Demand.palette_as_fin] at G
    have Z := wasteCap T.card
    omega
  intro T
  apply (sum_bound (Demand.palette 10 8 r) (Demand.palette 10 8 r) T).trans
  by_cases low : T.card ≤ q
  · apply ((check T).2.1 low).trans
    have M := clipped_area_bound (remain xs ys) qp low cap mass
    have F := floor_clip_eq mid (fun i hi => low.trans (floor i hi))
    have L := min_le_min_left T.card (by omega : q-3 ≤ a)
    have R := min_le_min_left T.card (by omega : q-2 ≤ b)
    simp only [lower,List.map_append,List.sum_append,List.map_cons,List.sum_cons,F,len]
    omega
  have H : T.card ≤ 4 := T.card_le_univ.trans (by simp [Demand.palette,Demand.middle,Demand.four])
  have I := (check T).2.2 (by omega)
  have J := actual_overflow qp len floor (by omega : q < T.card) H room
  have K := clip_complement (a::b::mid) T.card
  have eq : (remain xs ys).map (min T.card) = remain xs ys := by
    conv_rhs => rw [← List.map_id (remain xs ys)]
    exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
  rw [List.map_append,eq,List.sum_append]
  omega

#print axioms wide_cuts
end KiwiLean.S0047.TenWide
