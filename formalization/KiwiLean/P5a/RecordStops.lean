import KiwiLean.P5a.RecordLevel

/-! Stopping at first entry and immediately after consuming the
b-th visit. In particular the next level can start with the very next
step, which matters when the last consumed sign is positive. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def First (z : ℤ) (p : Word) : Prop :=
  height true p = z ∧ ∀ i < p.length, height true (p.take i) ≠ z

def Done (b : ℕ) (p : Word) : Prop :=
  ∃ (q : Word) (c : Bool), p = q ++ [c] ∧ height true q = 0 ∧ visits q + 1 = b

variable {b K n i : ℕ} {A : ℝ} {w p t : Word} {z : ℤ}

theorem first_free (z : ℤ) : Free (First z) := by
  intro p t hp ht
  by_contra ht'
  have hl : p.length < (p ++ t).length := by simp [List.length_pos_iff,ht']
  apply ht.2 p.length hl
  simpa using hp.1

theorem indices_mono : indices z p ⊆ indices z (p++t) := by
  intro i hi
  obtain ⟨hl,hh⟩ := mem_indices.mp hi
  exact mem_indices.mpr ⟨by rw [List.length_append]; omega,
    by rwa [List.take_append_of_le_length hl.le]⟩

theorem visits_mono (p t : Word) : visits p ≤ visits (p++t) := by
  rw [visits_eq,visits_eq]
  exact card_le_card indices_mono

theorem visits_take_bound (w : Word) (i : ℕ) : visits (w.take i) ≤ visits w := by
  simpa only [List.take_append_drop] using visits_mono (w.take i) (w.drop i)

theorem Done.count (h : Done b p) : visits p = b := by
  obtain ⟨q,c,rfl,hq,hb⟩ := h
  rw [visits_add _ _ hq,← hb]
  simp [visits,zeroAt,height]

theorem Done.before (h : Done b p) (hi : i < p.length) : visits (p.take i) < b := by
  obtain ⟨q,c,rfl,_,hb⟩ := h
  have hh : i ≤ q.length := by simpa using hi
  rw [List.take_append_of_le_length hh,← hb]
  exact Nat.lt_succ_of_le (visits_take_bound _ _)

theorem done_free (b : ℕ) : Free (Done b) := by
  intro p t hp ht
  by_contra ht'
  have hl : p.length < (p ++ t).length := by simp [List.length_pos_iff,ht']
  have hh := ht.before hl
  simp [hp.count] at hh

theorem used_stable (h : b ≤ visits p) (t : Word) : used b 0 (p++t) = used b 0 p := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    have hu := mem_used.mp hj
    exact mem_used.mpr ⟨indices_mono hu.1,by
      rw [List.take_append_of_le_length (used_return hj).1.le]
      exact hu.2⟩
  · rw [used_card,used_card,← visits_eq,← visits_eq,min_eq_left h,
      min_eq_left (h.trans (visits_mono p t))]

theorem picks_stable (h : b ≤ visits p) (t : Word) :
    picks b K A (p++t) = picks b K A p := by
  unfold picks
  rw [used_stable h]
  apply filter_congr
  intro i hi
  have hl := (used_return hi).1
  rw [List.getElem?_append_left hl,List.take_append_of_le_length hl.le]

theorem bad_persists (h : LevelBad b K A p) (t : Word) : LevelBad b K A (p++t) := by
  refine ⟨h.1.trans (visits_mono p t),?_⟩
  rw [picks_stable h.1]
  exact h.2

theorem hit_bad (n : ℕ) (hb : 0 < b) (K : ℕ) (A : ℝ) :
    prob n (hits (fun p ↦ Done b p ∧ LevelBad b K A p)) ≤ loss b K A := by
  refine le_trans (prob_mono ?_) (bad_level n hb K A)
  rintro _ _ ⟨p,t,rfl,hp,_⟩
  exact bad_persists hp.2 t

theorem first_exists (h : ∃ i ≤ w.length, height true (w.take i) = z) :
    ∃ p t : Word, p++t = w ∧ First z p := by
  let i := Nat.find h
  have hs : i ≤ w.length ∧ height true (w.take i) = z := Nat.find_spec h
  refine ⟨w.take i,w.drop i,List.take_append_drop _ _,hs.2,?_⟩
  intro j hj
  rw [List.length_take,min_eq_left hs.1] at hj
  rw [List.take_take,min_eq_left hj.le]
  exact fun he ↦ Nat.find_min h hj ⟨hj.le.trans hs.1,he⟩

theorem visits_snoc (w : Word) (c : Bool) :
    visits (w++[c]) = visits w + if height true w = 0 then 1 else 0 := by
  rw [visits,List.length_append,List.length_singleton,sum_range_succ]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by
      have he : zeroAt (w++[c]) i ↔ zeroAt w i := by
        unfold zeroAt; rw [List.take_append_of_le_length (mem_range.mp hi).le]
      rw [he]
  · have he : zeroAt (w++[c]) w.length ↔ height true w = 0 := by simp [zeroAt]
    by_cases hw : height true w = 0 <;> simp [he,hw]

theorem done_exists (hb : 0 < b) (hv : b ≤ visits w) :
    ∃ p t : Word, p++t = w ∧ Done b p := by
  have h : ∃ i ≤ w.length, b ≤ visits (w.take i) :=
    ⟨w.length,le_rfl,by simpa using hv⟩
  have hs := Nat.find_spec h
  refine ⟨w.take (Nat.find h),w.drop (Nat.find h),List.take_append_drop _ _,?_⟩
  cases he : Nat.find h with
  | zero =>
    rw [he] at hs
    simp [visits] at hs
    omega
  | succ i =>
    rw [he] at hs
    have hi : i < w.length := hs.1
    have hl : visits (w.take i) < b := by
      by_contra! hle
      exact Nat.find_min h (show i < Nat.find h by omega) ⟨hi.le,hle⟩
    rw [List.take_succ_eq_append_getElem hi] at hs ⊢
    rw [visits_snoc] at hs
    refine ⟨_,_,rfl,?_⟩
    split at hs <;> omega

#print axioms hit_bad
#print axioms done_exists
end
end KiwiLean.P5a.Replay
