module

public import KiwiLean.Wave50_8Words
import KiwiLean.Wave50_8Shuffle
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.InsertIdx

/-! Counting exact descent classes by separating the two sides of a turn. -/

@[expose] public section

namespace KiwiLean.Wave50_8

open Equiv Function List Wave50_8Shuffle

/-- Translate the cuts to the positions of a suffix. -/
noncomputable def suffixCuts (I : Finset ℕ) (offset : ℕ) : Finset ℕ :=
  I.preimage (offset + ·) (fun _ _ _ _ h => Nat.add_left_cancel h)

@[simp] theorem mem_suffixCuts {I : Finset ℕ} {offset i : ℕ} :
    i ∈ suffixCuts I offset ↔ offset + i ∈ I := Finset.mem_preimage

private abbrev CutWords (n : ℕ) (I : Finset ℕ) :=
  {w : List ℕ // w.Perm (List.range n) ∧ w.Pairwise (respects (· ∈ I))}

private theorem card_cutWords (n : ℕ) (I : Finset ℕ) : Nat.card (CutWords n I) = beta n I :=
  (Nat.card_congr (inverseWordsEquiv n (· ∈ I))).symm

private instance (n : ℕ) (I : Finset ℕ) : Finite (CutWords n I) :=
  Finite.of_equiv _ (inverseWordsEquiv n (· ∈ I))

private theorem respects_add {I : Finset ℕ} (offset x y : ℕ) :
    respects (fun j => j ∈ suffixCuts I offset) x y ↔
      respects (· ∈ I) (offset + x) (offset + y) := by
  simp only [respects, mem_suffixCuts, Nat.add_assoc, Nat.add_left_cancel_iff]

private theorem pairwise_add {I : Finset ℕ} (offset : ℕ) (w : List ℕ) :
    (w.map (offset + ·)).Pairwise (respects (· ∈ I)) ↔
      w.Pairwise (respects (· ∈ suffixCuts I offset)) := by
  rw [pairwise_map]
  exact ⟨Pairwise.imp fun h => (respects_add offset _ _).mpr h,
    Pairwise.imp fun h => (respects_add offset _ _).mp h⟩

private theorem range_split_turn (a b : ℕ) :
    List.range (a+1+b) = List.range a ++ a :: (List.range b).map (a+1+·) := by
  rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]

private def leftPart (a : ℕ) (w : List ℕ) := w.filter (fun x => decide (x < a))

private def rightPart (a : ℕ) (w : List ℕ) := w.filter (fun x => decide (a < x))

private theorem leftPart_perm {a b : ℕ} {w : List ℕ} (hw : w.Perm (List.range (a+1+b))) :
    (leftPart a w).Perm (List.range a) := by
  have hp := hw.filter (fun x => decide (x < a))
  rw [range_split_turn, filter_append] at hp
  have hl : (List.range a).filter (fun x => decide (x<a)) = List.range a :=
    filter_eq_self.mpr fun _ h => decide_eq_true (mem_range.mp h)
  have hr : (a :: (List.range b).map (a+1+·)).filter (fun x => decide (x<a)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq, mem_cons, mem_map] at hx ⊢
    rcases hx with rfl | ⟨y,_,rfl⟩ <;> omega
  rwa [hl, hr, append_nil] at hp

private theorem rightPart_perm {a b : ℕ} {w : List ℕ}
    (hw : w.Perm (List.range (a+1+b))) :
    (rightPart a w).Perm ((List.range b).map (a+1+·)) := by
  have hp := hw.filter (fun x => decide (a < x))
  rw [range_split_turn, filter_append] at hp
  have hl : (List.range a).filter (fun x => decide (a<x)) = [] :=
    filter_eq_nil_iff.mpr fun _ h => by simp [not_lt_of_ge (mem_range.mp h).le]
  have hr : (a :: (List.range b).map (a+1+·)).filter (fun x => decide (a<x)) =
      (List.range b).map (a+1+·) := by
    rw [filter_cons_of_neg (p := fun x => decide (a < x)) (by simp)]
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact decide_eq_true (by omega)
  rwa [hl, hr, nil_append] at hp

private def normalizedRight (a : ℕ) (w : List ℕ) :=
  (rightPart a w).map (· - (a+1))

private theorem map_normalizedRight (a : ℕ) (w : List ℕ) :
    (normalizedRight a w).map (a+1+·) = rightPart a w := by
  unfold normalizedRight
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (l := rightPart a w)]
  rw [List.map_inj_left]
  intro x hx
  have hh := (mem_filter.mp hx).2
  simp only [decide_eq_true_eq] at hh
  simp [Nat.add_sub_of_le (by omega : a+1 ≤ x)]

private def coarseLeft {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) : CutWords a I :=
  ⟨leftPart a w.val, leftPart_perm w.property.1, w.property.2.filter _⟩

private def coarseRight {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    CutWords b (suffixCuts I (a+1)) := by
  refine ⟨normalizedRight a w.val, ?_, ?_⟩
  · have hp := (rightPart_perm w.property.1).map (· - (a+1))
    simpa [normalizedRight, List.map_map, Function.comp_def] using hp
  · rw [← pairwise_add (a+1), map_normalizedRight]
    exact w.property.2.filter _

private theorem card_shuffleMask (a b : ℕ) :
    Nat.card {s : Finset (Fin (a+b)) // s.card = a} = (a+b).choose a := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : (Finset.univ.filter fun s : Finset (Fin (a+b)) => s.card = a) =
      Finset.univ.powersetCard a := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_fin]

private theorem beta_le_beta_inflate {a d : ℕ} (hd : 0 < d) {I J : Finset ℕ}
    (hscale : ∀ j, j ∈ J ↔ d*j ∈ I) : beta a J ≤ beta (a*d) I := by
  obtain ⟨q, hq⟩ := exists_block_inflation (m := a) (d := d) (· ∈ I)
  refine Nat.card_le_card_of_injective
    (fun p => ⟨inflate p.val q, hq p.val (fun i j h => (p.property i j h).trans (hscale j.val))⟩) ?_
  intro p r he
  apply Subtype.ext
  ext i
  let z : Fin d := ⟨0, hd⟩
  have hh := Equiv.congr_fun (congrArg Subtype.val he) (finProdFinEquiv (i,z))
  simp only [inflate_apply_block, Equiv.apply_eq_iff_eq] at hh
  exact congrArg (fun x : Fin a × Fin d => x.1.val) hh


private theorem turn_mem {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    a ∈ w.val := by
  apply w.property.1.mem_iff.mpr
  exact mem_range.mpr (by omega)

private theorem turn_pos_lt {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    w.val.idxOf a < a+1+b := by
  have hw : w.val.length = a+1+b := w.property.1.length_eq.trans length_range
  exact (idxOf_lt_length_iff.mpr (turn_mem w)).trans_le hw.le

private theorem erase_turn_length {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    (w.val.erase a).length = a+b := by
  rw [length_erase_of_mem (turn_mem w), w.property.1.length_eq, length_range]
  omega

private theorem left_erase_turn {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    (w.val.erase a).filter (fun x => decide (x<a)) = leftPart a w.val := by
  rw [(w.property.1.nodup_iff.mpr nodup_range).erase_eq_filter, filter_filter]
  apply filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨And.left, fun h => ⟨h,ne_of_lt h⟩⟩

private theorem right_erase_turn {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    (w.val.erase a).filter (fun x => !decide (x<a)) = rightPart a w.val := by
  rw [(w.property.1.nodup_iff.mpr nodup_range).erase_eq_filter, filter_filter]
  apply filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne,
    decide_eq_true_eq]
  omega

private theorem insert_turn {a b : ℕ} {I : Finset ℕ} (w : CutWords (a+1+b) I) :
    (w.val.erase a).insertIdx (w.val.idxOf a) a = w.val := by
  have hi := idxOf_lt_length_iff.mpr (turn_mem w)
  rw [erase_eq_eraseIdx_of_idxOf rfl]
  exact (congrArg ((w.val.eraseIdx (w.val.idxOf a)).insertIdx (w.val.idxOf a))
    (getElem_idxOf hi).symm).trans (insertIdx_eraseIdx_getElem hi)

private theorem range_split_block (a c b : ℕ) :
    List.range (a+c+b) =
      List.range a ++ (List.range c).map (a+·) ++ (List.range b).map (a+c+·) := by
  rw [List.range_add (n := a+c) (m := b), List.range_add (n := a) (m := c)]

private theorem mem_cutWord_iff {n x : ℕ} {I : Finset ℕ} (w : CutWords n I) :
    x ∈ w.val ↔ x < n := w.property.1.mem_iff.trans List.mem_range

private theorem mem_shifted_cutWord_iff {n off x : ℕ} {I : Finset ℕ}
    (w : CutWords n I) :
    x ∈ w.val.map (off+·) ↔ off ≤ x ∧ x < off+n := by
  simp only [mem_map, mem_cutWord_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    omega
  · intro h
    exact ⟨x-off, by omega, by omega⟩

private theorem turn_cross {a c x y : ℕ} {I : Finset ℕ}
    (hc : 0 < c) (hx : x < a) (hy : a+c ≤ y) :
    respects (· ∈ I) x y ∧ respects (· ∈ I) y x := by
  constructor <;> constructor <;> intro h <;> omega

private theorem turn_source_pair {a c x z : ℕ} {I : Finset ℕ}
    (ha : a ∈ I) (hc : a+c ∉ I) (hz : a ≤ z ∧ z < a+c)
    (hx : x < a ∨ a+c ≤ x) : respects (· ∈ I) z x := by
  constructor
  · intro h
    have : z = a := by omega
    rwa [this]
  · intro h
    have : x = a+c := by omega
    rwa [this]

private theorem turn_sink_pair {a c x z : ℕ} {I : Finset ℕ}
    (ha : a ∉ I) (hc : a+c ∈ I) (hz : a ≤ z ∧ z < a+c)
    (hx : x < a ∨ a+c ≤ x) : respects (· ∈ I) x z := by
  constructor
  · intro h
    have : x = a+c := by omega
    rwa [this]
  · intro h
    have : z = a := by omega
    rwa [this]

/-- Deleting a positional vertex gives two side words and a shuffle, together
with the deleted vertex's original rank. -/
theorem beta_turn_upper (a b : ℕ) (I : Finset ℕ) :
    beta (a+1+b) I ≤ (a+1+b) * (a+b).choose a * beta a I * beta b (suffixCuts I (a+1)) := by
  let p (x : ℕ) : Bool := decide (x<a)
  let mask (w : CutWords (a+1+b) I) : {s : Finset (Fin (a+b)) // s.card = a} :=
    ⟨positions p (w.val.erase a) (erase_turn_length w), by
      rw [positions_card, show (w.val.erase a).filter p = leftPart a w.val from left_erase_turn w,
        (leftPart_perm w.property.1).length_eq, length_range]⟩
  let S := Fin (a+1+b) × {s : Finset (Fin (a+b)) // s.card = a} ×
    CutWords a I × CutWords b (suffixCuts I (a+1))
  let encode (w : CutWords (a+1+b) I) : S :=
    (⟨w.val.idxOf a, turn_pos_lt w⟩, mask w, coarseLeft w, coarseRight w)
  have reconstruct (w : CutWords (a+1+b) I) :
      merge (mask w).val (coarseLeft w).val ((coarseRight w).val.map (a+1+·)) =
        w.val.erase a := by
    change merge (positions p (w.val.erase a) (erase_turn_length w))
      (leftPart a w.val) ((normalizedRight a w.val).map (a+1+·)) = _
    rw [map_normalizedRight, ← left_erase_turn w, ← right_erase_turn w]
    exact merge_positions p _ (erase_turn_length w)
  have hi : Injective encode := by
    intro w v he
    have hp := congrArg (fun z : S => z.1.val) he
    have hm := congrArg (fun z : S => z.2.1.val) he
    have hl := congrArg (fun z : S => z.2.2.1.val) he
    have hr := congrArg (fun z : S => z.2.2.2.val) he
    change w.val.idxOf a = v.val.idxOf a at hp
    change (mask w).val = (mask v).val at hm
    change (coarseLeft w).val = (coarseLeft v).val at hl
    change (coarseRight w).val = (coarseRight v).val at hr
    have he' : w.val.erase a = v.val.erase a := by
      rw [← reconstruct w, ← reconstruct v, hm, hl, hr]
    apply Subtype.ext
    rw [← insert_turn w, ← insert_turn v, he', hp]
  have h := Nat.card_le_card_of_injective encode hi
  simpa only [S, Nat.card_prod, Nat.card_fin, card_shuffleMask, card_cutWords,
    Nat.mul_assoc] using h

private theorem cutoff_match {a c : ℕ} {I : Finset ℕ}
    (h : a ∈ I ↔ a+c ∉ I) :
    (a ∈ I ∧ a+c ∉ I) ∨ (a ∉ I ∧ a+c ∈ I) := by
  by_cases ha : a ∈ I
  · exact Or.inl ⟨ha,h.mp ha⟩
  · exact Or.inr ⟨ha, by by_contra hc; exact ha (h.mpr hc)⟩

/-- If both external edges order the middle interval before the sides, or
both order it after them, place it at the chosen extreme and shuffle the sides. -/
theorem beta_block_turn_lower {a c b : ℕ} (I : Finset ℕ) (hc : 0 < c)
    (hturn : a ∈ I ↔ a+c ∉ I) :
    (a+b).choose a * beta a I * beta b (suffixCuts I (a+c)) ≤ beta (a+c+b) I := by
  obtain ⟨t, ht⟩ := exists_hasCuts c (· ∈ suffixCuts I a)
  let middle : CutWords c (suffixCuts I a) :=
    ⟨inverseWord t, inverseWord_perm t, (pairwise_inverseWord _ _).mpr ht⟩
  let T := middle.val.map (a+·)
  let S := {s : Finset (Fin (a+b)) // s.card = a} × CutWords a I ×
    CutWords b (suffixCuts I (a+c))
  let right (z : S) := z.2.2.val.map (a+c+·)
  let L (z : S) := z.2.1.val
  let shuffled (z : S) := merge z.1.val (L z) (right z)
  have hL (z : S) : (L z).length = a :=
    z.2.1.property.1.length_eq.trans length_range
  have hR (z : S) : (right z).length = b := by
    change (z.2.2.val.map (a+c+·)).length = b
    rw [length_map, z.2.2.property.1.length_eq, length_range]
  have hperm (z : S) : (shuffled z).Perm (L z ++ right z) :=
    merge_perm z.1.property (hL z) (hR z)
  have hinj : Injective shuffled := by
    intro u v he
    obtain ⟨hs,hl,hr⟩ := merge_inj (fun x => decide (x<a))
      u.1.property v.1.property (hL u) (hR u) (hL v) (hR v)
      (fun _ hx => decide_eq_true ((mem_cutWord_iff u.2.1).mp hx))
      (fun _ hx => decide_eq_false (by have h := (mem_shifted_cutWord_iff u.2.2).mp hx; omega))
      (fun _ hx => decide_eq_true ((mem_cutWord_iff v.2.1).mp hx))
      (fun _ hx => decide_eq_false (by have h := (mem_shifted_cutWord_iff v.2.2).mp hx; omega))
      he
    have hr' := congrArg (List.map (· - (a+c))) hr
    simp only [right, List.map_map, Function.comp_def, Nat.add_sub_cancel_left, List.map_id'] at hr'
    exact Prod.ext (Subtype.ext hs) (Prod.ext (Subtype.ext hl) (Subtype.ext hr'))
  have hrespect (z : S) : (shuffled z).Pairwise (respects (· ∈ I)) := by
    apply merge_pairwise z.1.property (hL z) (hR z) z.2.1.property.2
      ((pairwise_add (a+c) z.2.2.val).mpr z.2.2.property.2)
    intro x hx y hy
    exact turn_cross hc ((mem_cutWord_iff z.2.1).mp hx)
      ((mem_shifted_cutWord_iff z.2.2).mp hy).1
  have hT : T.Pairwise (respects (· ∈ I)) := (pairwise_add a _).mpr middle.property.2
  have hTmem (x : ℕ) (hx : x ∈ T) : a ≤ x ∧ x < a+c :=
    (mem_shifted_cutWord_iff middle).mp hx
  have hSmem (z : S) (x : ℕ) (hx : x ∈ shuffled z) : x < a ∨ a+c ≤ x := by
    rcases mem_append.mp ((hperm z).mem_iff.mp hx) with hx | hx
    · exact Or.inl ((mem_cutWord_iff z.2.1).mp hx)
    · exact Or.inr ((mem_shifted_cutWord_iff z.2.2).mp hx).1
  have hSrange (z : S) : (shuffled z).Perm (List.range a ++ (List.range b).map (a+c+·)) :=
    (hperm z).trans (z.2.1.property.1.append (z.2.2.property.1.map (a+c+·)))
  have hTrange : T.Perm ((List.range c).map (a+·)) := middle.property.1.map _
  have pFirst (z : S) : (T ++ shuffled z).Perm (List.range (a+c+b)) := by
    rw [range_split_block, append_assoc]
    exact (hTrange.append (hSrange z)).trans
      (List.perm_append_comm_assoc ((List.range c).map (a+·)) (List.range a)
        ((List.range b).map (a+c+·)))
  have pLast (z : S) : (shuffled z ++ T).Perm (List.range (a+c+b)) :=
    List.perm_append_comm.trans (pFirst z)
  have hcard : Nat.card S = (a+b).choose a * beta a I * beta b (suffixCuts I (a+c)) := by
    simp only [S, Nat.card_prod, card_shuffleMask, card_cutWords, Nat.mul_assoc]
  rw [← hcard, ← card_cutWords]
  rcases cutoff_match hturn with ⟨ha, hca⟩ | ⟨ha, hca⟩
  · refine Nat.card_le_card_of_injective (fun z : S => (⟨T ++ shuffled z, pFirst z,
      pairwise_append.mpr ⟨hT, hrespect z, fun x hx y hy =>
        turn_source_pair ha hca (hTmem x hx) (hSmem z y hy)⟩⟩ : CutWords (a+c+b) I)) ?_
    intro u v he
    exact hinj (List.append_cancel_left (congrArg Subtype.val he))
  · refine Nat.card_le_card_of_injective (fun z : S => (⟨shuffled z ++ T, pLast z,
      pairwise_append.mpr ⟨hrespect z, hT, fun x hx y hy =>
        turn_sink_pair ha hca (hTmem y hy) (hSmem z x hx)⟩⟩ : CutWords (a+c+b) I)) ?_
    intro u v he
    exact hinj (List.append_cancel_right (congrArg Subtype.val he))

/-- Deep-turn comparison for literal fine and sampled descent counts. -/
theorem beta_sampled_turn_comparison {a b d : ℕ} (I J : Finset ℕ) (hd : 0 < d)
    (hscale : ∀ j, j ∈ J ↔ d*j ∈ I) (hturn : a ∈ J ↔ a+1 ∉ J) :
    (a*d+b*d).choose (a*d) * beta (a+1+b) J ≤
      (a+1+b) * (a+b).choose a * beta ((a+1+b)*d) I := by
  have hL : beta a J ≤ beta (a*d) I := beta_le_beta_inflate hd hscale
  have hR : beta b (suffixCuts J (a+1)) ≤ beta (b*d) (suffixCuts I (a*d+d)) := by
    apply beta_le_beta_inflate hd
    intro j
    simp only [mem_suffixCuts, hscale]
    rw [Nat.mul_add, Nat.mul_succ, Nat.mul_comm d a]
  have hT : a*d ∈ I ↔ a*d+d ∉ I := by
    have hl := hscale a
    have hr := hscale (a+1)
    rw [Nat.mul_comm d a] at hl
    rw [Nat.mul_succ, Nat.mul_comm d a] at hr
    exact hl.symm.trans (hturn.trans hr.not)
  have hD := beta_block_turn_lower (a := a*d) (b := b*d) I hd hT
  have hU := beta_turn_upper a b J
  calc
    _ ≤ (a*d+b*d).choose (a*d) *
        ((a+1+b) * (a+b).choose a * beta a J * beta b (suffixCuts J (a+1))) :=
      Nat.mul_le_mul_left _ hU
    _ = (a+1+b) * (a+b).choose a *
        ((a*d+b*d).choose (a*d) * beta a J * beta b (suffixCuts J (a+1))) := by ac_rfl
    _ ≤ (a+1+b) * (a+b).choose a *
        ((a*d+b*d).choose (a*d) * beta (a*d) I * beta (b*d) (suffixCuts I (a*d+d))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hR)
    _ ≤ _ := by
      have hn : (a+1+b)*d = a*d+d+b*d := by simp only [Nat.add_mul, Nat.one_mul]
      rw [hn]
      exact Nat.mul_le_mul_left _ hD

#print axioms beta_turn_upper
#print axioms beta_block_turn_lower
#print axioms beta_sampled_turn_comparison

end KiwiLean.Wave50_8
