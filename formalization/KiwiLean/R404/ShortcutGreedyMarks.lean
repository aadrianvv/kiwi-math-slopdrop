import KiwiLean.R404.ShortcutPackingCount
import Mathlib.Data.List.Pairwise

/-! R404 SHORTCUTS §4: explicit greedy marks along a finite ordered
path. Alternate pairs of marks are disjoint wide intervals, so the
proved segment cap controls the number of pauses. Any subarc with
large diameter must contain a mark strictly between its endpoints. -/

noncomputable section

open Set Function
open scoped Classical List

namespace KiwiLean.R404

def shortcutGreedyMarks {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (a : ℝ) : ℕ → List ℕ
  | 0 => [0]
  | n+1 =>
    let marks := shortcutGreedyMarks path a n
    if a ≤ dist (path (marks.headD 0)) (path (n+1)) then (n+1)::marks else marks

theorem shortcutGreedyMarks_bounds {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (a : ℝ) (n : ℕ) :
    0 ∈ shortcutGreedyMarks path a n ∧ (∀ i ∈ shortcutGreedyMarks path a n, i ≤ n) ∧
      (shortcutGreedyMarks path a n).Pairwise (fun i j => j < i) := by
  induction n with
  | zero => simp [shortcutGreedyMarks]
  | succ n ih =>
    rw [shortcutGreedyMarks]
    split_ifs with h
    · refine ⟨List.mem_cons_of_mem _ ih.1,?_,List.pairwise_cons.mpr ⟨?_,ih.2.2⟩⟩
      · intro i hi
        exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ le_rfl) (fun hi => (ih.2.1 i hi).trans (Nat.le_succ n))
      · intro i hi
        exact Nat.lt_succ_of_le (ih.2.1 i hi)
    · exact ⟨ih.1,fun i hi => (ih.2.1 i hi).trans (Nat.le_succ n),ih.2.2⟩

private theorem greedy_headD_mem {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (a : ℝ) (n : ℕ) :
    (shortcutGreedyMarks path a n).headD 0 ∈ shortcutGreedyMarks path a n := by
  have H := (shortcutGreedyMarks_bounds path a n).1
  cases h : shortcutGreedyMarks path a n with
  | nil => rw [h] at H; simp at H
  | cons j Q => simp

private theorem greedy_headD_max {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (a : ℝ) (n : ℕ) :
    ∀ i ∈ shortcutGreedyMarks path a n, i ≤ (shortcutGreedyMarks path a n).headD 0 := by
  have hP := (shortcutGreedyMarks_bounds path a n).2.2
  cases h : shortcutGreedyMarks path a n with
  | nil => simp
  | cons j Q =>
    rw [h,List.pairwise_cons] at hP
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact le_rfl
    · exact (hP.1 i hi).le

theorem shortcutGreedyMarks_previous {X : Type*} [PseudoMetricSpace X]
    (path : ℕ → X) {a : ℝ} (ha : 0 < a) {n i : ℕ} (hi : i ≤ n) :
    ∃ j ∈ shortcutGreedyMarks path a n, j ≤ i ∧ dist (path j) (path i) < a ∧
      ∀ k ∈ shortcutGreedyMarks path a n, j < k → i < k := by
  induction n generalizing i with
  | zero =>
    have H : i = 0 := by omega
    subst i
    exact ⟨0,by simp [shortcutGreedyMarks],le_rfl,by simpa only [dist_self] using ha,
      fun k _ hk => hk⟩
  | succ n ih =>
    rw [shortcutGreedyMarks]
    split_ifs with h
    · by_cases hi' : i ≤ n
      · obtain ⟨j,hj,hji,hD,hMax⟩ := ih hi'
        refine ⟨j,List.mem_cons_of_mem _ hj,hji,hD,?_⟩
        intro k hk hjk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact Nat.lt_succ_of_le hi'
        · exact hMax k hk hjk
      · have hi₀ : i = n+1 := by omega
        subst i
        exact ⟨n+1,List.mem_cons_self,le_rfl,by simpa only [dist_self] using ha,fun _ _ h => h⟩
    · by_cases hi' : i ≤ n
      · exact ih hi'
      · have hi₀ : i = n+1 := by omega
        subst i
        let j := (shortcutGreedyMarks path a n).headD 0
        have hj := greedy_headD_mem path a n
        have hjn := (shortcutGreedyMarks_bounds path a n).2.1 j hj
        exact ⟨j,hj,hjn.trans (Nat.le_succ n),lt_of_not_ge h,
          fun k hk hjk => (not_lt_of_ge (greedy_headD_max path a n k hk) hjk).elim⟩

private def greedyListPoint (S : List ℕ) (i : ℕ) : ℕ := S[i]?.getD 0

theorem shortcutGreedyMarks_adjacent_jump {X : Type*} [PseudoMetricSpace X]
    (path : ℕ → X) (a : ℝ) (n i : ℕ) (hi : i+1 < (shortcutGreedyMarks path a n).length) :
    a ≤ dist (path (greedyListPoint (shortcutGreedyMarks path a n) (i+1)))
      (path (greedyListPoint (shortcutGreedyMarks path a n) i)) := by
  induction n generalizing i with
  | zero => simp [shortcutGreedyMarks] at hi
  | succ n ih =>
    by_cases h : a ≤ dist (path ((shortcutGreedyMarks path a n).headD 0)) (path (n+1))
    · have hEq : shortcutGreedyMarks path a (n+1) = (n+1)::shortcutGreedyMarks path a n := by
        simp only [shortcutGreedyMarks,h,ite_true]
      rw [hEq] at hi ⊢
      cases i with
      | zero =>
        unfold greedyListPoint
        simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        cases h' : shortcutGreedyMarks path a n with
        | nil => simp [h'] at hi
        | cons j Q => simpa [h'] using h
      | succ i =>
        simpa only [greedyListPoint,List.getElem?_cons_succ] using
          (ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi))
    · have hEq : shortcutGreedyMarks path a (n+1) = shortcutGreedyMarks path a n := by
        simp only [shortcutGreedyMarks,h,ite_false]
      rw [hEq] at hi ⊢
      exact ih i hi

theorem shortcutGreedyMarks_count_le {X : Type*} [PseudoMetricSpace X]
    (path : ℕ → X) (a : ℝ) (n : ℕ) :
    (shortcutGreedyMarks path a n).length ≤ 2*shortcutPackingCount path (n+1) a+1 := by
  let S := shortcutGreedyMarks path a n
  let m := S.length/2
  let F (i : Fin m) : Packet :=
    (S[2*i.val+1]'(by have H := i.isLt; dsimp only [m] at H; omega),
     S[2*i.val]'(by have H := i.isLt; dsimp only [m] at H; omega))
  let Q : Finset Packet := Finset.univ.image F
  have hP := (shortcutGreedyMarks_bounds path a n).2.2
  have hDec (j k : ℕ) (hjk : j < k) (hk : k < S.length) :
      S[k] < S[j]'(hjk.trans hk) :=
    List.pairwise_iff_getElem.mp hP _ _ _ _ hjk
  have hJ (i : Fin m) : 2*i.val+1 < S.length := by have H := i.isLt; dsimp only [m] at H; omega
  have hBefore {i j : Fin m} (h : i < j) : (F j).2 < (F i).1 := by
    exact hDec (2*i.val+1) (2*j.val) (by have H : i.val < j.val := h; omega) (by have H := hJ j; omega)
  have hValid (i : Fin m) : ValidPacket path (n+1) a (F i) := by
    refine ⟨hDec _ _ (by omega) (hJ i),?_,?_⟩
    · have H := (shortcutGreedyMarks_bounds path a n).2.1 _ (List.getElem_mem (show 2*i.val < S.length by
        have H := hJ i; omega))
      exact Nat.lt_succ_of_le H
    · have hJ' : 2*i.val < S.length := by have H := hJ i; omega
      have hh := shortcutGreedyMarks_adjacent_jump path a n (2*i.val) (hJ i)
      change a ≤ dist (path (greedyListPoint S (2*i.val+1))) (path (greedyListPoint S (2*i.val))) at hh
      simpa only [greedyListPoint,List.getElem?_eq_getElem (hJ i),List.getElem?_eq_getElem hJ',Option.getD_some] using hh
  have hi : Function.Injective F := by
    intro i j h
    rcases lt_trichotomy i j with hij|rfl|hji
    · have H := hBefore hij
      rw [h] at H
      exact (not_lt_of_ge (hValid j).1.le H).elim
    · rfl
    · have H := hBefore hji
      rw [h] at H
      exact (not_lt_of_ge (hValid j).1.le H).elim
  have hPack : ValidPacking path (n+1) a Q := by
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact hValid i
    · intro p hp q hq hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      apply (packet_disjoint_iff (hValid i).1.le (hValid j).1.le).mpr
      rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg F h)) with h|h
      · exact Or.inr (hBefore h)
      · exact Or.inl (hBefore h)
  have hc : Q.card = m := by
    rw [show Q = Finset.univ.image F from rfl,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have H := packing_card_le_shortcutPackingCount hPack
  rw [hc] at H
  change S.length ≤ _
  dsimp only [m] at H
  omega

theorem exists_interior_greedy_mark_of_far_pair {X : Type*} [PseudoMetricSpace X]
    (path : ℕ → X) {a : ℝ} (ha : 0 < a) {n i j : ℕ} (hij : i < j) (hj : j ≤ n)
    (hStep : ∀ i < n, dist (path i) (path (i+1)) ≤ a)
    (hFar : 3*a < dist (path i) (path j)) :
    ∃ k ∈ shortcutGreedyMarks path a n, i < k ∧ k < j := by
  by_contra hn
  obtain ⟨ki,hki,hkii,hDi,hLatei⟩ := shortcutGreedyMarks_previous path ha (hij.le.trans hj)
  obtain ⟨kj,hkj,hkjj,hDj,hLatej⟩ := shortcutGreedyMarks_previous path ha hj
  by_cases hk : kj ≤ i
  · have H : ki = kj := by
      rcases lt_trichotomy ki kj with h|rfl|h
      · exact (not_lt_of_ge hk (hLatei _ hkj h)).elim
      · rfl
      · exact (not_lt_of_ge (hkii.trans hij.le) (hLatej _ hki h)).elim
    rw [← H] at hDj
    have H' := dist_triangle (path i) (path ki) (path j)
    rw [dist_comm (path i) (path ki)] at H'
    linarith only [H',hDi,hDj,hFar,ha]
  · obtain ⟨kp,hkp,hkpp,hDp,hLatep⟩ := shortcutGreedyMarks_previous path ha (show j-1 ≤ n by omega)
    have hkp' : kp ≤ i := by
      by_contra! h
      exact hn ⟨kp,hkp,h,(lt_of_le_of_lt hkpp (by omega))⟩
    have He : kp = ki := by
      rcases lt_trichotomy kp ki with h|rfl|h
      · exact (not_lt_of_ge (hkii.trans (by omega)) (hLatep _ hki h)).elim
      · rfl
      · exact (not_lt_of_ge hkp' (hLatei _ hkp h)).elim
    rw [He] at hDp
    have hLast := hStep (j-1) (by omega)
    rw [show j-1+1=j by omega] at hLast
    have HD := dist_triangle (path i) (path ki) (path j)
    have H'D := dist_triangle (path ki) (path (j-1)) (path j)
    rw [dist_comm (path i) (path ki)] at HD
    linarith only [HD,H'D,hDi,hDp,hLast,hFar]

#print axioms shortcutGreedyMarks_count_le
#print axioms exists_interior_greedy_mark_of_far_pair

end KiwiLean.R404
