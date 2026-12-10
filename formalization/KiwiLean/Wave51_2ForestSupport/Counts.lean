import KiwiLean.Wave51_2ForestSupport.Deletion

namespace KiwiLean.Wave51_2

def PermWords (h : List ℤ) := {w : List ℤ // w.Perm h}

instance (h : List ℤ) : Finite (PermWords h) := by
  let f : PermWords h → {l // l ∈ h.permutations.toFinset} :=
    fun w => ⟨w.val, by simpa [List.mem_permutations] using w.property⟩
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (congrArg (fun z : {l : List ℤ // l ∈ h.permutations.toFinset} => z.val) he)

noncomputable def wordsEquiv (h : List ℤ) (n : ℕ) (hn : n = h.length) :
    WordClass n h ≃ PermWords h := by
  apply Equiv.ofBijective (fun w : WordClass n h => (⟨List.ofFn w.val,w.property⟩ : PermWords h))
  constructor
  · intro x y he
    exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val he))
  · intro w
    have hl : w.val.length = n := w.property.length_eq.trans hn.symm
    let f : Fin n → ℤ := fun i => w.val.get (Fin.cast hl.symm i)
    have he : List.ofFn f = w.val := by
      have aux (v : List ℤ) (k : ℕ) (H : v.length = k) :
          List.ofFn (fun j : Fin k => v.get (Fin.cast H.symm j)) = v := by
        subst k
        exact List.ofFn_get v
      exact aux w.val n hl
    exact ⟨⟨f, he ▸ w.property⟩, Subtype.ext he⟩

theorem step_getD_agree {n : ℕ} [NeZero n] (a : Fin n → ℤ) {i : ℕ} (hi : i < n) :
    degreeStep a i = (List.ofFn a)[i]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn]
  unfold degreeStep
  congr 1
  exact Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi])

theorem rotatedSum_zero_lt {n : ℕ} [NeZero n] (a : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    rotatedSum (degreeStep a) n 0 k = ((List.ofFn a).take k).sum := by
  rw [← partialSum_getD]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := (Finset.mem_range.mp hi).trans_le hk
  simp only [zero_add, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hin]
  exact step_getD_agree a hin

theorem good_word_iff (h : List ℤ) (n m : ℕ) [NeZero n] (hs : h.sum = -(m : ℤ))
    (ha : ∀ a ∈ h, -1 ≤ a) (w : WordClass n h) :
    GoodRotation (degreeStep w.val) n m 0 ↔ ForestWord m (List.ofFn w.val) := by
  have H (k : ℕ) (hk : k < n) := rotatedSum_zero_lt w.val (Nat.le_of_lt hk)
  unfold GoodRotation ForestWord
  simp only [List.length_ofFn]
  exact ⟨fun h => ⟨fun a ha' => ha a (w.property.mem_iff.mp ha'), w.property.sum_eq.trans hs,
            fun k hk => by rw [← H k hk]; exact h k hk⟩,
         fun h k hk => by rw [H k hk]; exact h.2.2 k hk⟩

noncomputable def blocksWordsEquiv (h : List ℤ) (m : ℕ) :
    BlockClass m h ≃ {w : PermWords h // ForestWord m w.val} := by
  let f : BlockClass m h → {w : PermWords h // ForestWord m w.val} :=
    fun v => ⟨⟨v.val.flatten,v.property.2.2⟩,by
      have H := flatten_forest v.property.2.1
      rw [v.property.1] at H
      exact H⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (flatten_inj x.property.2.1 y.property.2.1
      (congrArg (fun z => z.val.val) he))
  · intro w
    obtain ⟨vs,hl,hf,hb⟩ := exists_blocks w.property
    exact ⟨⟨vs,hl,hb,hf ▸ w.val.property⟩,Subtype.ext (Subtype.ext hf)⟩

theorem rotation_count_blocks (h : List ℤ) (m : ℕ) (hn : 0 < h.length)
    (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    (h.length : ℤ) * (Nat.card (BlockClass m h) : ℤ) =
      (Nat.card (PermWords h) : ℤ) * (m : ℤ) := by
  classical
  let _ : NeZero h.length := ⟨Nat.ne_of_gt hn⟩
  let e := wordsEquiv h h.length rfl
  let P (w : WordClass h.length h) := GoodRotation (degreeStep w.val) h.length m 0
  have eh (w : WordClass h.length h) : P w ↔ ForestWord m (e w).val :=
    good_word_iff h h.length m hs ha w
  have HB : Nat.card (BlockClass m h) = Nat.card {w // P w} :=
    Nat.card_congr ((blocksWordsEquiv h m).trans (Equiv.subtypeEquiv e eh).symm)
  have HP : Nat.card (PermWords h) = Nat.card (WordClass h.length h) := Nat.card_congr e.symm
  have Hcard :
      (Nat.card {w // P w} : ℤ) =
        ∑ w : WordClass h.length h, if P w then (1 : ℤ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  rw [HB, HP, Hcard, Nat.card_eq_fintype_card]
  exact class_rotation_count h m (by positivity) hs ha

def LeafPos (w : List ℤ) := {i : Fin w.length // w.get i = -1}

instance (w : List ℤ) : Fintype (LeafPos w) := inferInstanceAs (Fintype {i : Fin w.length // w.get i = -1})

theorem leafPos_count (w : List ℤ) : Nat.card (LeafPos w) = w.count (-1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {i : Fin w.length // w.get i = -1} = _
  rw [Fintype.card_subtype]
  let L := (List.finRange w.length).filter (fun i => w.get i == -1)
  have he : L.toFinset = Finset.univ.filter (fun i : Fin w.length => w.get i = -1) := by
    rw [List.toFinset_filter, List.toFinset_finRange]
    ext i
    simp
  rw [← he, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.count_eq_length_filter]
  have hw : w = (List.finRange w.length).map w.get :=
    (List.ofFn_get w).symm.trans List.ofFn_eq_map
  conv_rhs => rw [hw, List.filter_map, List.length_map]
  rfl

def LeafMarkedWords (h : List ℤ) := Σ w : PermWords h, LeafPos w.val

theorem leafMarked_ext {h : List ℤ} {x y : LeafMarkedWords h}
    (h₁ : x.fst = y.fst) (h₂ : x.snd.val.val = y.snd.val.val) : x = y := by
  cases x with
  | mk w i =>
    cases y with
    | mk v j =>
      dsimp only at h₁ h₂
      subst v
      have he : i = j := Subtype.ext (Fin.ext h₂)
      cases he
      rfl

theorem leafMarked_count (h : List ℤ) :
    Nat.card (LeafMarkedWords h) = Nat.card (PermWords h) * h.count (-1) := by
  classical
  let _ := Fintype.ofFinite (PermWords h)
  rw [LeafMarkedWords, Nat.card_sigma]
  simp_rw [leafPos_count, fun w : PermWords h => w.property.count_eq (-1)]
  simp [Nat.card_eq_fintype_card]

def insertLeaf (h : List ℤ) (x : Fin ((-1 : ℤ)::h).length × PermWords h) :
    LeafMarkedWords ((-1 : ℤ)::h) := by
  let j := x.1.val
  let w := x.2.val
  have Hlen : j ≤ w.length := by
    have H := x.1.isLt
    have E := x.2.property.length_eq
    simp only [List.length_cons] at H
    exact (Nat.le_of_lt_succ H).trans_eq E.symm
  let newW := w.insertIdx j (-1)
  have Hperm : newW.Perm ((-1 : ℤ)::h) :=
    (List.perm_insertIdx _ _ Hlen).trans (x.2.property.cons _)
  have Hj : j < newW.length := by
    rw [List.length_insertIdx_of_le_length Hlen]
    exact Nat.lt_succ_of_le Hlen
  have Hval : newW.get ⟨j,Hj⟩ = -1 := List.getElem_insertIdx_self Hj
  exact ⟨⟨newW,Hperm⟩,⟨⟨j,Hj⟩,Hval⟩⟩

noncomputable def leafEquiv (h : List ℤ) :
    (Fin ((-1 : ℤ)::h).length × PermWords h) ≃ LeafMarkedWords ((-1 : ℤ)::h) := by
  apply Equiv.ofBijective (insertLeaf h)
  constructor
  · intro x y he
    have hj := congrArg (fun z : LeafMarkedWords ((-1 : ℤ)::h) => z.2.val.val) he
    have hw := congrArg (fun z : LeafMarkedWords ((-1 : ℤ)::h) => z.1.val) he
    change x.1.val = y.1.val at hj
    change x.2.val.insertIdx x.1.val (-1) = y.2.val.insertIdx y.1.val (-1) at hw
    apply Prod.ext (Fin.ext hj)
    apply Subtype.ext
    rw [← hj] at hw
    have hh := congrArg (fun l : List ℤ => l.eraseIdx x.1.val) hw
    simpa only [List.eraseIdx_insertIdx_self] using hh
  · intro x
    let j := x.2.val.val
    let w := x.1.val
    have hj : j < w.length := x.2.val.isLt
    have hx : w[j]? = some (-1) := List.getElem?_eq_some_iff.mpr ⟨hj,x.2.property⟩
    have hperm : (w.eraseIdx j).Perm h := by
      have hh := (List.perm_eraseIdx_of_getElem?_eq
        (l₂ := (-1 : ℤ)::h) (n := 0) hx).2 x.1.property
      simpa using hh
    let J : Fin ((-1 : ℤ)::h).length := ⟨j, hj.trans_eq x.1.property.length_eq⟩
    refine ⟨(J,⟨w.eraseIdx j,hperm⟩),?_⟩
    have eqw : (w.eraseIdx j).insertIdx j (-1) = w := by
      have ht := List.insertIdx_eraseIdx_getElem hj
      rw [show w[j] = -1 from x.2.property] at ht
      exact ht
    have H : (insertLeaf h (J,⟨w.eraseIdx j,hperm⟩)).fst = x.fst := Subtype.ext eqw
    exact leafMarked_ext H rfl

theorem perm_word_leaf_recurrence (h : List ℤ) :
    Nat.card (PermWords ((-1 : ℤ)::h)) * (h.count (-1) + 1) =
      (h.length+1) * Nat.card (PermWords h) := by
  have HC := Nat.card_congr (leafEquiv h)
  rw [Nat.card_prod, Nat.card_fin, leafMarked_count] at HC
  simpa using HC.symm

noncomputable def qcard (α : Type) : ℚ := Nat.card α

def rise (x : ℕ) (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (x+j : ℚ)

theorem rise_succ (x k : ℕ) : rise x (k+1) = rise x k * (x+k : ℚ) :=
  Finset.prod_range_succ _ _

theorem rise_pos (x k : ℕ) (hx : 0 < x) : 0 < rise x k := by
  apply Finset.prod_pos
  intro i _
  positivity

theorem perm_word_leaf_recurrence_rat (h : List ℤ) :
    qcard (PermWords ((-1 : ℤ)::h)) * (h.count (-1) + 1 : ℚ) =
      (h.length+1 : ℚ) * qcard (PermWords h) := by
  unfold qcard
  exact_mod_cast perm_word_leaf_recurrence h

theorem perm_word_leaf_iterate (h : List ℤ) (k : ℕ) :
    rise (h.count (-1)+1) k * qcard (PermWords (List.replicate k (-1) ++ h)) =
      rise (h.length+1) k * qcard (PermWords h) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise_succ, rise_succ]
    have recur :=  perm_word_leaf_recurrence_rat (List.replicate k (-1) ++ h)
    simp only [List.count_append, List.count_replicate_self, List.length_append,
      List.length_replicate, Nat.cast_add] at recur
    simp only [List.replicate_succ, List.cons_append, Nat.cast_add,Nat.cast_one]
    linear_combination rise (h.count (-1)+1) k * recur + (h.length + 1 + (k : ℚ)) * ih

theorem blocks_cast_count (h : List ℤ) (m : ℕ) (hn : 0 < h.length)
    (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    (h.length : ℚ) * qcard (BlockClass m h) = (m : ℚ) * qcard (PermWords h) := by
  unfold qcard
  rw [mul_comm (m : ℚ)]
  exact_mod_cast rotation_count_blocks h m hn hs ha

theorem permWords_card_pos (h : List ℤ) : 0 < qcard (PermWords h) := by
  have : Nonempty (PermWords h) := ⟨⟨h,List.Perm.refl _⟩⟩
  have H : 0 < Nat.card (PermWords h) := Nat.card_pos
  unfold qcard
  exact_mod_cast H

theorem prescribed_singleton_probability (p : List Bool) (h : List ℤ)
    (hm : p.count true < p.length) (hn : 0 < h.length)
    (hs : h.sum = -((p.length - p.count true : ℕ) : ℤ))
    (ha : ∀ a ∈ h, -1 ≤ a) :
    qcard (ForcedClass p (List.replicate (p.count true) (-1) ++ h)) /
      qcard (BlockClass p.length (List.replicate (p.count true) (-1) ++ h)) =
      ((p.length - p.count true : ℕ) : ℚ) / (p.length : ℚ) *
      (rise (h.count (-1)+1) (p.count true) / rise h.length (p.count true)) := by
  let k := p.count true
  let baseM := p.length-k
  let full := List.replicate k (-1) ++ h
  have hl : full.length = h.length + k := by simp [full, Nat.add_comm]
  have hln : 0 < full.length := by omega
  have hm' : 0 < baseM := by dsimp [baseM,k]; omega
  have hall : ∀ a ∈ full, -1 ≤ a := by
    intro a ha'
    rcases List.mem_append.mp ha' with hh | hh
    · have hEq := List.eq_of_mem_replicate hh
      omega
    · exact ha a hh
  have hfull : full.sum = -(p.length : ℤ) := by
    simp only [full,List.sum_append,List.sum_replicate,nsmul_eq_mul,hs]
    dsimp [k,baseM]
    omega
  have Hb := blocks_cast_count h baseM hn hs ha
  have Hf := blocks_cast_count full p.length hln hfull hall
  have Hr := perm_word_leaf_iterate h k
  have hW := permWords_card_pos full
  have hC : qcard (BlockClass p.length full) ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at Hf
    have hh : (0 : ℚ) < p.length := by exact_mod_cast (show 0 < p.length by omega)
    linarith only [mul_pos hh hW,Hf]
  have rise_slide : rise (h.length+1) k * (h.length : ℚ) =
      rise h.length k * (full.length : ℚ) := by
    rw [hl,Nat.cast_add]
    induction k with
    | zero => simp [rise]
    | succ k ih =>
      rw [rise_succ, rise_succ]
      simp only [Nat.cast_add,Nat.cast_one]
      linear_combination ((h.length : ℚ) + k + 1) * ih
  have Hleaf : qcard (ForcedClass p full) = qcard (BlockClass baseM h) := by
    unfold qcard
    rw [prescribed_singleton_count]
  change qcard (ForcedClass p full) / qcard (BlockClass p.length full) =
      (baseM : ℚ) / (p.length : ℚ) * (rise (h.count (-1)+1) k / rise h.length k)
  rw [Hleaf]
  have Hn : (h.length : ℚ) ≠ 0 := by positivity
  have Hm : (p.length : ℚ) ≠ 0 := by exact_mod_cast (show p.length ≠ 0 by omega)
  have HQ : rise h.length k ≠ 0 := ne_of_gt (rise_pos _ _ hn)
  have HQ' : rise (h.length+1) k ≠ 0 := ne_of_gt (rise_pos _ _ (by omega))
  have HwEq : qcard (PermWords h) =
      rise (h.count (-1)+1) k / rise (h.length+1) k * qcard (PermWords full) := by
    field_simp
    linear_combination -Hr
  have HbEq : qcard (BlockClass baseM h) = (baseM : ℚ) * qcard (PermWords h) / (h.length : ℚ) := by
    apply (eq_div_iff Hn).2
    simpa only [mul_comm] using Hb
  have HfEq : qcard (PermWords full) =
      (full.length : ℚ) * qcard (BlockClass p.length full) / (p.length : ℚ) := by
    apply (eq_div_iff Hm).2
    simpa only [mul_comm] using Hf.symm
  rw [HbEq,HwEq,HfEq]
  field_simp
  linear_combination -rise (h.count (-1)+1) k * rise_slide

end KiwiLean.Wave51_2
