import KiwiLean.Wave51_2ForestSupport.Cycle

namespace KiwiLean.Wave51_2

/-- The walk of a forest with m>0 has a unique first unit descent. -/
theorem first_tree_cut (a : ℕ → ℤ) (n : ℕ) (m : ℤ)
    (hm : 0 < m) (htotal : partialSum a n = -m)
    (hstep : ∀ i < n, -1 ≤ a i) :
    ∃ k ≤ n, 0 < k ∧ partialSum a k = -1 ∧
      ∀ l < k, 0 ≤ partialSum a l := by
  have ex : ∃ i, partialSum a i < 0 := ⟨n, by omega⟩
  let k := Nat.find ex
  have hk : k ≤ n := Nat.find_min' ex (by omega : partialSum a n < 0)
  have hneg : partialSum a k < 0 := Nat.find_spec ex
  have hpre (l : ℕ) (hl : l < k) : 0 ≤ partialSum a l :=
    le_of_not_gt (Nat.find_min ex hl)
  have hz : partialSum a 0 = 0 := by simp [partialSum]
  have hk0 : 0 < k := by
    by_contra! he
    have eqn : k = 0 := by omega
    rw [eqn,hz] at hneg
    omega
  refine ⟨k,hk,hk0,?_,hpre⟩
  have hk1 : k-1+1 = k := by omega
  have h := prefix_succ a (k-1)
  rw [hk1] at h
  have hb := hstep (k-1) (by omega)
  have hc := hpre (k-1) (by omega)
  omega

theorem partialSum_shift (a : ℕ → ℤ) (k l : ℕ) :
    partialSum a (k+l) = partialSum a k + partialSum (fun i => a (k+i)) l := by
  induction l with
  | zero => simp [partialSum]
  | succ l ih =>
    rw [← Nat.add_assoc, prefix_succ, ih, prefix_succ, add_assoc]

/-- Cutting after the first component gives an admissible smaller forest. -/
theorem forest_cut (a : ℕ → ℤ) (n : ℕ) (m : ℤ) (hm : 0 < m)
    (htotal : partialSum a n = -m)
    (hgood : ∀ i < n, 0 < m + partialSum a i)
    (hstep : ∀ i < n, -1 ≤ a i) :
    ∃ k ≤ n, 0 < k ∧ partialSum a k = -1 ∧
      (∀ l < k, 0 ≤ partialSum a l) ∧
      partialSum (fun i => a (k+i)) (n-k) = -(m-1) ∧
      (∀ l < n-k, 0 < m-1 + partialSum (fun i => a (k+i)) l) := by
  obtain ⟨k,hkn,hkp,hk,hpre⟩ := first_tree_cut a n m hm htotal hstep
  refine ⟨k,hkn,hkp,hk,hpre,?_,?_⟩
  · have h := partialSum_shift a k (n-k)
    rw [Nat.add_sub_of_le hkn, htotal, hk] at h
    omega
  · intro l hl
    have hp := hgood (k+l) (by omega)
    rw [partialSum_shift a k l, hk] at hp
    omega

/-- For valid forest words the cut is unique using only the strict prefix conditions. -/
theorem forest_cut_unique (a : ℕ → ℤ) (k l : ℕ)
    (hk : partialSum a k = -1) (hl : partialSum a l = -1)
    (hpreK : ∀ i < k, 0 ≤ partialSum a i)
    (hpreL : ∀ i < l, 0 ≤ partialSum a i) :
    k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have := hpreL k h
    omega
  · exact h
  · have := hpreK l h
    omega

/-- The first tree cut occupies one symbol exactly when its root is a leaf. -/
theorem first_tree_singleton_iff (a : ℕ → ℤ) (k : ℕ)
    (hk : partialSum a k = -1) (hpre : ∀ i < k, 0 ≤ partialSum a i) :
    k = 1 ↔ a 0 = -1 := by
  have h : partialSum a 1 = a 0 := by simp [partialSum]
  constructor
  · intro he
    rw [he,h] at hk
    exact hk
  · intro he
    have hzero : partialSum a 0 = 0 := by simp [partialSum]
    refine forest_cut_unique a k 1 hk (h.trans he) hpre ?_
    intro i hi
    have : i = 0 := by omega
    simp [this, hzero]

/-- Inserting a whole valid tree in front of an admissible remainder is reversible. -/
theorem forest_cut_converse (a : ℕ → ℤ) (n k : ℕ) (m : ℤ)
    (hkn : k ≤ n) (hm : 0 < m)
    (hk : partialSum a k = -1) (hp : ∀ i < k, 0 ≤ partialSum a i)
    (ht : partialSum (fun i => a (k+i)) (n-k) = -(m-1))
    (hg : ∀ i < n-k, 0 < m-1 + partialSum (fun j => a (k+j)) i) :
    partialSum a n = -m ∧ ∀ i < n, 0 < m + partialSum a i := by
  constructor
  · have h := partialSum_shift a k (n-k)
    rw [Nat.add_sub_of_le hkn, hk, ht] at h
    omega
  · intro i hi
    by_cases h : i < k
    · have := hp i h
      omega
    · have hki : k ≤ i := by omega
      have h := partialSum_shift a k (i-k)
      rw [Nat.add_sub_of_le hki,hk] at h
      have := hg (i-k) (by omega)
      omega

def TreeBlock (w : List ℤ) : Prop :=
  (∀ a ∈ w, -1 ≤ a) ∧ w.sum = -1 ∧ ∀ k < w.length, 0 ≤ (w.take k).sum

def ForestWord (m : ℕ) (w : List ℤ) : Prop :=
  (∀ a ∈ w, -1 ≤ a) ∧ w.sum = -(m : ℤ) ∧
    ∀ k < w.length, 0 < (m : ℤ) + (w.take k).sum

theorem partialSum_getD (w : List ℤ) (k : ℕ) :
    partialSum (fun i => w[i]?.getD 0) k = (w.take k).sum := by
  induction k generalizing w with
  | zero => simp [partialSum]
  | succ k ih =>
    cases w with
    | nil => simp [partialSum]
    | cons a w =>
      have h := partialSum_shift (fun i => (a :: w)[i]?.getD 0) 1 k
      simp only [List.take_succ_cons, List.sum_cons]
      rw [Nat.add_comm] at h
      rw [h]
      have h1 : partialSum (fun i => (a :: w)[i]?.getD 0) 1 = a := by
        simp [partialSum]
      rw [h1]
      congr 1
      simpa only [Nat.one_add, List.getElem?_cons_succ] using ih w

theorem concat_tree_forest {v w : List ℤ} {m : ℕ}
    (hv : TreeBlock v) (hw : ForestWord m w) : ForestWord (m+1) (v++w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hv.1 a ha
    · exact hw.1 a ha
  · rw [List.sum_append,hv.2.1,hw.2.1]
    push_cast
    ring
  · intro k hk
    by_cases h : k < v.length
    · have hp := hv.2.2 k h
      rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      push_cast
      omega
    · have hkw : k-v.length < w.length := by rw [List.length_append] at hk; omega
      have hp := hw.2.2 _ hkw
      rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,hv.2.1]
      push_cast
      omega

theorem first_split_list {m : ℕ} (hm : 0 < m) {w : List ℤ}
    (hw : ForestWord m w) :
    ∃ v u, w = v++u ∧ TreeBlock v ∧ ForestWord (m-1) u := by
  let a (i : ℕ) := w[i]?.getD 0
  have hp (k : ℕ) : partialSum a k = (w.take k).sum := partialSum_getD w k
  have hs : ∀ i < w.length, -1 ≤ a i := by
    intro i hi
    have H := hw.1 w[i] (List.getElem_mem (l := w) hi)
    simpa [a, List.getElem?_eq_getElem hi] using H
  have hc : partialSum a w.length = -(m : ℤ) := by rw [hp,List.take_length,hw.2.1]
  have hg (i : ℕ) (hi : i < w.length) : 0 < (m : ℤ) + partialSum a i := by
    rw [hp]; exact hw.2.2 i hi
  obtain ⟨k,hkn,hkp,hk,hpre,ht,hrest⟩ := forest_cut a w.length m (by exact_mod_cast hm) hc hg hs
  have he (l : ℕ) :
      partialSum (fun i => a (k+i)) l = ((w.drop k).take l).sum := by
    have hh := partialSum_getD (w.drop k) l
    simpa only [a,List.getElem?_drop, Nat.add_comm] using hh
  have hklen : (w.take k).length = k := by simp [Nat.min_eq_left hkn]
  refine ⟨w.take k,w.drop k,(List.take_append_drop k w).symm,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact fun a ha => hw.1 a (List.mem_of_mem_take ha)
  · rwa [hp] at hk
  · intro i hi
    rw [hklen] at hi
    have hh := hpre i hi
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    simpa only [hp] using hh
  · exact fun a ha => hw.1 a (List.mem_of_mem_drop ha)
  · rw [show (w.drop k).sum = partialSum (fun i => a (k+i)) (w.length-k) by
           rw [he, ← List.length_drop, List.take_length], ht]
    omega
  · intro i hi
    rw [List.length_drop] at hi
    rw [← he]
    have := hrest i hi
    omega

theorem forest_zero_iff (w : List ℤ) : ForestWord 0 w ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a t =>
      have bad := h.2.2 0 (by simp)
      simp at bad
  · rintro rfl
    simp [ForestWord]

theorem flatten_forest {vs : List (List ℤ)} (hs : ∀ v ∈ vs, TreeBlock v) :
    ForestWord vs.length vs.flatten := by
  induction vs with
  | nil => exact (forest_zero_iff _).2 rfl
  | cons v tail ih =>
    exact concat_tree_forest
      (hs v (by simp)) (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))

theorem exists_blocks {m : ℕ} {w : List ℤ} (h : ForestWord m w) :
    ∃ vs : List (List ℤ), vs.length = m ∧ vs.flatten = w ∧ ∀ v ∈ vs, TreeBlock v := by
  induction m generalizing w with
  | zero => exact ⟨[], rfl, ((forest_zero_iff _).1 h).symm, by simp⟩
  | succ m ih =>
    obtain ⟨v,u,he,hv,hu⟩ := first_split_list (Nat.zero_lt_succ m) h
    obtain ⟨ls,hl,hr,ht⟩ := ih hu
    exact ⟨v::ls, by simp [hl], by simpa [hr] using he.symm, by simpa using ⟨hv,ht⟩⟩

theorem take_length_append (v s : List ℤ) :
    (v++s).take v.length = v := by
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem tree_prefix_same {v u : List ℤ} (hv : TreeBlock v) (hu : TreeBlock u)
    {s t : List ℤ} (h : v++s = u++t) : v = u := by
  have he : v.length = u.length := by
    rcases lt_trichotomy v.length u.length with hh | hh | hh
    · have htake := congrArg (List.take v.length) h
      rw [take_length_append, List.take_append_of_le_length (Nat.le_of_lt hh)] at htake
      have hh' := hu.2.2 _ hh
      rw [← htake,hv.2.1] at hh'
      omega
    · exact hh
    · have htake := congrArg (List.take u.length) h
      rw [take_length_append, List.take_append_of_le_length (Nat.le_of_lt hh)] at htake
      have hh' := hv.2.2 _ hh
      rw [htake,hu.2.1] at hh'
      omega
  have htake := congrArg (List.take v.length) h
  rw [take_length_append,he,take_length_append] at htake
  exact htake

theorem flatten_inj {vs us : List (List ℤ)} (hv : ∀ v ∈ vs, TreeBlock v)
    (hu : ∀ u ∈ us, TreeBlock u) (h : vs.flatten = us.flatten) : vs = us := by
  induction vs generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u t =>
      have h1 := hu u (by simp)
      have he : u = [] := by
        have hh : u = [] ∧ ∀ l ∈ t, l = [] := by simpa using h.symm
        exact hh.1
      simp [he, TreeBlock] at h1
  | cons v s ih =>
    cases us with
    | nil =>
      have h1 := hv v (by simp)
      have he : v = [] := by
        have hh : v = [] ∧ ∀ l ∈ s, l = [] := by simpa using h
        exact hh.1
      simp [he, TreeBlock] at h1
    | cons u t =>
      change v ++ s.flatten = u ++ t.flatten at h
      have he := tree_prefix_same (hv v (by simp)) (hu u (by simp)) h
      subst u
      rw [List.append_cancel_left_eq] at h
      have ht := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
        (fun a ha => hu a (List.mem_cons_of_mem _ ha)) h
      rw [ht]

/-- Every valid degree word is the concatenation of exactly one ordered list of tree blocks. -/
theorem forest_blocks_unique {m : ℕ} {w : List ℤ} (h : ForestWord m w) :
    ∃! vs : List (List ℤ), vs.length = m ∧ vs.flatten = w ∧ ∀ v ∈ vs, TreeBlock v := by
  obtain ⟨vs,hl,hf,hv⟩ := exists_blocks h
  exact ⟨vs,⟨hl,hf,hv⟩,fun us hu => flatten_inj hu.2.2 hv (hu.2.1.trans hf.symm)⟩

end KiwiLean.Wave51_2
