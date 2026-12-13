import KiwiLean.P5a.RecordGreedy
import KiwiLean.P5a.SpreadCompare

/-! No assumption that a probability space carrying an infinite
fair sequence has been supplied. All the skeleton scores are priced
by recursion on finite chronological boolean words. -/
namespace KiwiLean.P5a.Replay
open Finset Forest Forest.Spread
open scoped Classical
noncomputable section

def pack (B m : ℕ) (w : Word) : ℕ :=
  sSup {n | ∃ u, Request B m 0 0 w u ∧ u.length ≤ B*m ∧ u.length = n}

theorem attain_pack (B m : ℕ) (w : Word) :
    ∃ u, Request B m 0 0 w u ∧ u.length ≤ B*m ∧ u.length = pack B m w := by
  let Z := {n | ∃ u, Request B m 0 0 w u ∧ u.length ≤ B*m ∧ u.length = n}
  have hn : Z.Nonempty := ⟨0,[],⟨by simp,by simp,by simp,by simp⟩,by simp,rfl⟩
  have hb : BddAbove Z := by
    refine ⟨B*m,?_⟩
    rintro n ⟨_,_,h,rfl⟩
    exact h
  exact Nat.sSup_mem hn hb

theorem levels_map (x : ℤ) (w : Word) :
    levels x w = (List.range w.length).map (fun i ↦ x + height true (w.take i)) := by
  induction w generalizing x with
  | nil => simp [levels]
  | cons c w ih =>
    rw [levels,List.length_cons,List.range_succ_eq_map,ih]
    simp [List.map_map,Function.comp_def,height,add_assoc]

theorem height_walk (w : Word) {i : ℕ} (hi : i ≤ w.length) :
    walk (signAt w) i = (height true (w.take i) : ℝ) := by
  induction i with
  | zero => simp [walk,height]
  | succ i ih =>
    have h : i < w.length := hi
    rw [walk,sum_range_succ]
    change walk (signAt w) i + signAt w i = _
    rw [ih h.le,List.take_succ_eq_append_getElem h,
      height_add,height,height,add_zero,Int.cast_add,signAt,List.getElem?_eq_getElem h]
    cases w[i] <;> norm_num [inc]

theorem le_pack {B m n : ℕ} {u : List ℕ} {w : Word} {x : ℕ → ℝ}
    (hw : w.length = n) (hx : ∀ i < n, x i = signAt w i) (h : Witness B m n x u) :
    u.length ≤ pack B m w := by
  let U := u.map (fun i : ℕ ↦ (i:ℤ))
  have hs : U.Sublist (levels 0 w) := by
    have hh := h.1.map (fun p ↦ ⌊p.1⌋)
    rw [List.map_map,List.map_map] at hh
    have he : (List.range n).map ((fun p : ℝ × ℝ ↦ ⌊p.1⌋) ∘
        (fun j ↦ (walk x j,x j))) = levels 0 w := by
      rw [levels_map,hw]
      apply List.map_congr_left
      intro i hi
      have h' := List.mem_range.mp hi
      have hw' : walk x i = walk (signAt w) i := by
        exact sum_congr rfl fun j hj ↦ hx j ((mem_range.mp hj).trans h')
      simp only [Function.comp_apply,hw',height_walk w (by omega : i ≤ w.length),
        Int.floor_intCast,zero_add]
    rw [he] at hh
    simpa [U,Function.comp_def] using hh
  have hc : ∀ i : ℤ, U.count i ≤ B := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      unfold U
      rw [List.count_map_of_injective u (fun i : ℕ ↦ (i:ℤ)) Nat.cast_injective]
      exact h.2.2.2.1 _
    · rw [List.count_eq_zero_of_not_mem hi]
      exact Nat.zero_le _
  have hr : Request B m 0 0 w U := by
    refine ⟨hs,?_,?_,hc⟩
    · simpa [U,List.pairwise_map] using h.2.1
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := h.2.2.1 j hj
      omega
  unfold pack
  refine le_csSup ?_ ⟨U,hr,?_,by simp [U]⟩
  · refine ⟨B*m,?_⟩
    rintro n ⟨_,_,hn,rfl⟩
    exact hn
  · simpa [U] using h.2.2.2.2

def mirror (w : Word) := w.map (!·)

theorem mirror_flip {i : ℕ} {w : Word} (h : i < w.length) :
    -signAt w i = signAt (mirror w) i := by
  rw [signAt,signAt,mirror,List.getElem?_map,List.getElem?_eq_getElem h]
  cases w[i] <;> norm_num

theorem av_mirror (n : ℕ) (f : Word → ℝ) :
    av n (fun w ↦ f (mirror w)) = av n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [av_succ,av_succ n f]
    change (av n (fun w ↦ f (true :: mirror w)) + av n (fun w ↦ f (false :: mirror w)))/2 = _
    rw [ih (fun w ↦ f (true::w)), ih (fun w ↦ f (false::w)), add_comm]

theorem cylinder_price {n : ℕ} (l : List ℝ) (hl : l.length ≤ n)
    (hs : ∀ z ∈ l, z = 1 ∨ z = -1) :
    prob n (fun w ↦ (List.range l.length).map (signAt w) = l) = (1/2:ℝ)^l.length := by
  induction l generalizing n with
  | nil => simp [prob,av_const]
  | cons z l ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have ht := ih (n := n) (Nat.le_of_succ_le_succ hl)
        (fun t h ↦ hs t (List.mem_cons_of_mem _ h))
      have he (c : Bool) (w : Word) : (List.range (z::l).length).map (signAt (c::w)) =
          signAt (c::w) 0 :: (List.range l.length).map (signAt w) := by
        rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
      rw [prob_step]
      unfold prob at ht ⊢
      simp only [he,List.cons.injEq]
      rw [List.length_cons,pow_succ]
      rcases hs z List.mem_cons_self with rfl | rfl <;>
        norm_num [signAt,av_const] at ht ⊢ <;> linarith only [ht]

#print axioms le_pack
#print axioms cylinder_price
end
end KiwiLean.P5a.Replay
