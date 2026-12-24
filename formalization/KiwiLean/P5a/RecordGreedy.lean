import KiwiLean.P5a.RecordStops

/-! A capped ordered sublist specifies the visited levels. Replace
each dense level by its first b visits after finishing the previous
one, retaining a genuine sublist witness for all remaining levels. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def levels : ℤ → Word → List ℤ
  | _, [] => []
  | x, c :: w => x :: levels (x + inc true c) w

def strip (h : ℤ) (u : List ℤ) := u.filter (fun x ↦ !(x == h))

structure Request (B m : ℕ) (h x : ℤ) (w : Word) (u : List ℤ) : Prop where
  within : u.Sublist (levels x w)
  ordered : u.Pairwise (· ≤ ·)
  limits : ∀ i ∈ u, h ≤ i ∧ i < h + m
  cap : ∀ i, u.count i ≤ B

variable {b B m : ℕ} {h x : ℤ} {u : List ℤ} {w p t : Word}

theorem levels_add (p t : Word) (x : ℤ) :
    levels x (p++t) = levels x p ++ levels (x + height true p) t := by
  induction p generalizing x with
  | nil => simp [levels,height]
  | cons c p ih => simp only [List.cons_append,levels,ih,height,add_assoc]

theorem levels_count (x h : ℤ) (w : Word) :
    (levels x w).count h = (indices (x-h) w).card := by
  induction w generalizing x with
  | nil => simp [levels,indices]
  | cons c w ih =>
    rw [levels,List.count_cons,ih,indices_card_cons]
    rw [show x+inc true c-h = x-h+inc true c by omega]
    simp [sub_eq_zero]

theorem levels_own (x : ℤ) (w : Word) : (levels x w).count x = visits w := by
  rw [levels_count,sub_self,visits_eq]

theorem first_count (hp : First (h-x) p) : (levels x p).count h = 0 := by
  rw [levels_count,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hl,he⟩ := mem_indices.mp hi
  exact hp.2 i hl (by omega)

theorem strip_length (h : ℤ) (u : List ℤ) : u.length = u.count h + (strip h u).length := by
  induction u with
  | nil => simp [strip]
  | cons i u ih =>
    unfold strip at *
    rw [List.length_cons,List.count_cons,List.filter_cons]
    by_cases h' : i = h <;> simp [h'] <;> omega

theorem Request.restrict (hu : Request B (m+1) h x w u) {y : ℤ} {v : Word}
    (hs : (strip h u).Sublist (levels y v)) : Request B m (h+1) y v (strip h u) := by
  refine ⟨hs,hu.ordered.filter _,?_,?_⟩
  · intro j hj
    have hh : j ∈ u ∧ j ≠ h := by simpa [strip] using hj
    have hx := hu.limits j hh.1
    omega
  · intro j
    exact (List.filter_sublist.count_le j).trans (hu.cap j)

theorem Request.skip (hu : Request B (m+1) h x w u) :
    Request B m (h+1) x w (strip h u) :=
  hu.restrict (List.filter_sublist.trans hu.within)

theorem greedy_cut (hu : Request B (m+1) h x w u) (hb : 0 < b) (hd : b ≤ u.count h) :
    ∃ p t v : Word, p ++ (t ++ v) = w ∧ First (h-x) p ∧ Done b t ∧
      Request B m (h+1) (h + height true t) v (strip h u) := by
  have hc : b ≤ (levels x w).count h := hd.trans (hu.within.count_le h)
  have he : ∃ i ≤ w.length, height true (w.take i) = h-x := by
    have hv := hb.trans_le hc
    rw [levels_count,Finset.card_pos] at hv
    obtain ⟨i,hi⟩ := hv
    obtain ⟨hl,hh⟩ := mem_indices.mp hi
    exact ⟨i,hl.le,by omega⟩
  obtain ⟨p,t,rfl,hp⟩ := first_exists he
  have hl : x + height true p = h := by rw [hp.1]; omega
  rw [levels_add,hl,List.count_append,first_count hp,zero_add,levels_own] at hc
  obtain ⟨q,v,rfl,hq⟩ := done_exists hb hc
  refine ⟨p,q,v,rfl,hp,hq,hu.restrict ?_⟩
  obtain ⟨s,c,rfl,hs,hb'⟩ := hq
  have hpre : (levels x (p++s)).count h < b := by
    rw [levels_add,hl,List.count_append,first_count hp,zero_add,levels_own]
    omega
  have hpos : x + height true (p++s) = h := by rw [height_add,hs,add_zero,hl]
  have hsub : u.Sublist (levels x (p++s) ++ (h :: levels (h + inc true c) v)) := by
    have hr := hu.within
    rw [List.append_assoc s,← List.append_assoc p s,levels_add,hpos] at hr
    exact hr
  obtain ⟨a,l,rfl,ha,hl'⟩ := List.sublist_append_iff.mp hsub
  have hmem : h ∈ l := by
    by_contra ht
    have hh := ha.count_le h
    rw [List.count_append,List.count_eq_zero_of_not_mem ht] at hd
    omega
  have hempty : strip h a = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hlo := (hu.limits i (List.mem_append.mpr (.inl hi))).1
    have hhi := (List.pairwise_append.mp hu.ordered).2.2 i hi h hmem
    simp [le_antisymm hhi hlo]
  have htail := hl'.filter (fun i ↦ !(i == h))
  have hz : (strip h l).Sublist (levels (h + inc true c) v) := by
    have hh : (strip h l).Sublist (strip h (levels (h + inc true c) v)) := by
      simpa [strip] using htail
    exact hh.trans List.filter_sublist
  rw [height_add,hs,zero_add,height,height,add_zero]
  unfold strip at hempty ⊢
  rw [List.filter_append,hempty,List.nil_append]
  exact hz

#print axioms greedy_cut
end
end KiwiLean.P5a.Replay
