import KiwiLean.Wave51_2ForestSupport.Counts

namespace KiwiLean.Wave51_2

theorem marked_iff_indices (p : List Bool) (v : List (List ℤ))
    (h : v.length = p.length) :
    (∃ r, DeleteMarked p v r) ↔ ∀ i : ℕ, p[i]? = some true → v[i]? = some [-1] := by
  constructor
  · rintro ⟨r, hr⟩
    induction hr with
    | nil => simp
    | marked hd ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ] at hi ⊢
        exact ih (marked_lengths hd).1 i hi
    | free b hd ih =>
      intro i hi
      cases i with
      | zero => simp at hi
      | succ i =>
        rw [List.getElem?_cons_succ] at hi ⊢
        exact ih (marked_lengths hd).1 i hi
  · intro H
    induction p generalizing v with
    | nil =>
      have hz : v = [] := List.length_eq_zero_iff.mp h
      rw [hz]
      exact ⟨[], .nil⟩
    | cons b p ih =>
      cases v with
      | nil => simp at h
      | cons a t =>
        have ht : t.length = p.length := by simpa using h
        obtain ⟨u, hu⟩ := ih t ht (fun i hi => H (i+1) hi)
        cases b with
        | false => exact ⟨a::u, .free a hu⟩
        | true =>
          have he : a = [-1] := by simpa using H 0 rfl
          rw [he]
          exact ⟨u, .marked hu⟩

theorem rise_eq_choose (x k : ℕ) :
    rise x k = (k.factorial : ℚ) * ((x+k-1).choose k : ℚ) := by
  unfold rise
  have hh := Nat.ascFactorial_eq_prod_range x k
  have hh' : (x.ascFactorial k : ℚ) = ∏ j ∈ Finset.range k, (x+j : ℚ) := by
    exact_mod_cast hh
  rw [← hh',Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul]

theorem split_leaves (h : List ℤ) (k : ℕ) (hk : k ≤ h.count (-1)) :
    ∃ r : List ℤ, h.Perm (List.replicate k (-1) ++ r) := by
  induction k generalizing h with
  | zero => exact ⟨h,by simp⟩
  | succ k ih =>
    have Hpos : 0 < h.count (-1) := by omega
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.count_pos_iff.mp Hpos)
    have hperm := (List.getElem_cons_eraseIdx_perm hi).symm
    rw [he] at hperm
    have Hcount := hperm.count_eq (-1)
    have Hk : k ≤ (h.eraseIdx i).count (-1) := by simp at Hcount; omega
    obtain ⟨r,hr⟩ := ih (h.eraseIdx i) Hk
    exact ⟨r, by simpa [List.replicate_succ] using hperm.trans (hr.cons (-1))⟩

def blockClassCongr {h g : List ℤ} (m : ℕ) (e : h.Perm g) : BlockClass m h ≃ BlockClass m g :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro w
    change (_ ∧ _ ∧ w.flatten.Perm h) ↔ (_ ∧ _ ∧ w.flatten.Perm g)
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.trans e⟩,fun h => ⟨h.1,h.2.1,h.2.2.trans e.symm⟩⟩)

def forcedClassCongr {h g : List ℤ} (p : List Bool) (e : h.Perm g) : ForcedClass p h ≃ ForcedClass p g :=
  Equiv.subtypeEquiv (blockClassCongr p.length e) (fun _ => Iff.rfl)

theorem prescribed_probability_arbitrary (p : List Bool) (h : List ℤ)
    (hm : p.count true < p.length) (hn : p.length ≤ h.length)
    (hs : h.sum = -(p.length : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    qcard (ForcedClass p h) / qcard (BlockClass p.length h) =
      ((p.length - p.count true : ℕ) : ℚ) / (p.length : ℚ) *
      ((h.count (-1)).choose (p.count true) : ℚ) /
      ((h.length-1).choose (p.count true) : ℚ) := by
  by_cases hk : p.count true ≤ h.count (-1)
  · obtain ⟨r,hr⟩ := split_leaves h _ hk
    have he := hr.length_eq
    simp only [List.length_append,List.length_replicate] at he
    have hc := hr.count_eq (-1)
    simp only [List.count_append,List.count_replicate_self] at hc
    have hs' := hr.sum_eq
    simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul,hs] at hs'
    have hsum : r.sum = -((p.length - p.count true : ℕ) : ℤ) := by omega
    have hrpos : 0 < r.length := by omega
    have ha' (a : ℤ) (ha' : a ∈ r) : -1 ≤ a := ha a (hr.mem_iff.mpr (List.mem_append_right _ ha'))
    have H := prescribed_singleton_probability p r hm hrpos hsum ha'
    have hf := Nat.card_congr (forcedClassCongr p hr)
    have hb := Nat.card_congr (blockClassCongr p.length hr)
    have hf' : qcard (ForcedClass p h) = qcard (ForcedClass p (List.replicate (p.count true) (-1) ++ r)) := by
      unfold qcard
      exact_mod_cast hf
    have hb' : qcard (BlockClass p.length h) = qcard (BlockClass p.length (List.replicate (p.count true) (-1) ++ r)) := by
      unfold qcard
      exact_mod_cast hb
    rw [hf',hb',H,rise_eq_choose,rise_eq_choose]
    rw [show r.count (-1)+1+p.count true-1 = h.count (-1) by omega,
      show r.length + p.count true - 1 = h.length - 1 by omega]
    have hn' : (((h.length-1).choose (p.count true) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hh : (p.length : ℚ) ≠ 0 := by exact_mod_cast (show p.length ≠ 0 by omega)
    field_simp
  · have hh : IsEmpty (ForcedClass p h) := ⟨fun w => by
      obtain ⟨r,hr⟩ := w.property
      have HC := ((marked_histogram hr).symm.trans w.val.property.2.2).count_eq (-1)
      simp only [List.count_append,List.count_replicate_self] at HC
      omega⟩
    have he : qcard (ForcedClass p h) = 0 := by unfold qcard; simp
    rw [he,Nat.choose_eq_zero_of_lt (by omega : h.count (-1) < p.count true)]
    simp

def treeAt {m : ℕ} {h : List ℤ} (w : BlockClass m h) (i : Fin m) : List ℤ :=
  w.val.get (Fin.cast w.property.1.symm i)

def leafTrees {m : ℕ} {h : List ℤ} (w : BlockClass m h) : Finset (Fin m) :=
  Finset.univ.filter (fun i => treeAt w i = [-1])

def mask {m : ℕ} (S : Finset (Fin m)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ S))

theorem mask_length {m : ℕ} (S : Finset (Fin m)) : (mask S).length = m := List.length_ofFn

theorem mask_count {m : ℕ} (S : Finset (Fin m)) : (mask S).count true = S.card := by
  let L := (List.finRange m).filter (fun i => decide (i ∈ S))
  have HL : L.toFinset = S := by
    rw [List.toFinset_filter, List.toFinset_finRange]
    ext i
    simp
  rw [← HL, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.count_eq_length_filter, mask, List.ofFn_eq_map,List.filter_map,List.length_map]
  simp [HL,L,Function.comp_def]

theorem marked_mask_iff {m : ℕ} {h : List ℤ} (S : Finset (Fin m))
    (w : BlockClass m h) :
    (∃ r, DeleteMarked (mask S) w.val r) ↔ S ⊆ leafTrees w := by
  rw [marked_iff_indices (mask S) w.val (w.property.1.trans (mask_length S).symm)]
  constructor
  · intro H i hi
    have Hmask : (mask S)[i.val]? = some true := by
      simp [mask, i.isLt, hi]
    have Hv := H _ Hmask
    simp only [leafTrees,Finset.mem_filter,Finset.mem_univ,true_and]
    have hw : i.val < w.val.length := by rw [w.property.1]; exact i.isLt
    rwa [List.getElem?_eq_getElem hw, Option.some_inj] at Hv
  · intro H j hj
    have hjm : j < m := by
      have hh := (List.getElem?_eq_some_iff.mp hj).1
      rwa [mask_length] at hh
    let i : Fin m := ⟨j,hjm⟩
    have hi : i ∈ S := by
      simpa [i,mask,List.getElem?_ofFn,hjm] using hj
    have hw : j < w.val.length := by rw [w.property.1]; exact hjm
    have he := Finset.mem_filter.mp (H hi)
    rw [List.getElem?_eq_getElem hw, Option.some_inj]
    exact he.2

noncomputable def subsetSingletonEquiv {m : ℕ} (h : List ℤ) (S : Finset (Fin m)) :
    {w : BlockClass m h // S ⊆ leafTrees w} ≃ ForcedClass (mask S) h := by
  let E : BlockClass m h ≃ BlockClass (mask S).length h :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro w; simp [mask_length])
  have HE (w : BlockClass m h) : (E w).val = w.val := rfl
  apply Equiv.subtypeEquiv E
  intro w
  rw [HE]
  exact (marked_mask_iff S w).symm

theorem subset_singleton_probability (h : List ℤ) (m : ℕ)
    (hn : m ≤ h.length) (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a)
    (S : Finset (Fin m)) (hk : S.card < m) :
    qcard {w : BlockClass m h // S ⊆ leafTrees w} / qcard (BlockClass m h) =
      ((m - S.card : ℕ) : ℚ) / (m : ℚ) * ((h.count (-1)).choose S.card : ℚ) /
      ((h.length-1).choose S.card : ℚ) := by
  have H := Nat.card_congr (subsetSingletonEquiv h S)
  have he : qcard {w : BlockClass m h // S ⊆ leafTrees w} = qcard (ForcedClass (mask S) h) := by
    unfold qcard
    exact_mod_cast H
  rw [he]
  have hn' : (mask S).length ≤ h.length := by rw [mask_length]; exact hn
  have hm' : (mask S).count true < (mask S).length := by simpa [mask_length,mask_count] using hk
  have hsum : h.sum = -((mask S).length : ℤ) := by rw [mask_length]; exact hs
  have HH := prescribed_probability_arbitrary (mask S) h hm' hn' hsum ha
  have ht : qcard (BlockClass (mask S).length h) = qcard (BlockClass m h) := by rw [mask_length]
  rw [ht,mask_length,mask_count] at HH
  exact HH

end KiwiLean.Wave51_2
