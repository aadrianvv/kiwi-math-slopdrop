module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Cardinal.Finite

/-! Primitive rotations and rooted cycles at fixed descent cuts. -/
@[expose] public section
namespace KiwiLean.Wave50_8Necklace
open Equiv Equiv.Perm

variable {α β : Type*} [Fintype α] [LinearOrder α]

def WithinBlock (p : Perm α) (block : α → β) : Prop :=
  ∀ ⦃x y⦄, x < y → block x = block y → p x < p y

theorem blocks_distinguish_orbit_points {p : Perm α} {block : α → β}
    (hc : p.IsCycleOn Set.univ) (hb : WithinBlock p block) :
    Function.Injective (fun (x : α) (j : ℕ) => block ((p ^ j) x)) := by
  have noStrict {x y : α} (hu : x < y)
      (he : ∀ j : ℕ, block ((p ^ j) x) = block ((p ^ j) y)) : False := by
    have forced (j : ℕ) : (p ^ j) x < (p ^ j) y := by
      induction j with
      | zero => simpa using hu
      | succ j ih => simpa only [pow_succ', mul_apply] using hb ih (he j)
    have hc' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hc
    obtain ⟨k, _, hk⟩ := hc'.exists_pow_eq (a := x) (b := y) (by simp) (by simp)
    have hmono : StrictMono (fun j : ℕ => (p ^ (j * k)) x) := by
      apply strictMono_nat_of_lt_succ
      intro j
      rw [Nat.add_mul, one_mul, pow_add, mul_apply, hk]
      exact forced (j * k)
    have hpos : 0 < orderOf p := orderOf_pos _
    have hlt := hmono hpos
    simp [pow_mul, pow_orderOf_eq_one] at hlt
  intro x y h
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (noStrict hxy (congrFun h)).elim
  · exact hxy
  · exact (noStrict hyx (congrFun h.symm)).elim

section FiniteWords

variable {n : ℕ} [NeZero n]
variable [LinearOrder β]

/-- The itinerary of one position through a cyclically labeled word, compared lexicographically. -/
def profile (p : Perm (Fin n)) (w : Fin n → β) (i : Fin n) : Lex (Fin n → β) :=
  toLex fun j => w ((p ^ j.val) i)

omit [NeZero n] [LinearOrder β] in
private theorem profile_at (p : Perm (Fin n)) (w : Fin n → β) (i j : Fin n) :
    profile p w i j = w ((p ^ j.val) i) := rfl

omit [LinearOrder β] in
private theorem profile_at_zero (p : Perm (Fin n)) (w : Fin n → β) (i : Fin n) :
    profile p w i 0 = w i := by simp [profile_at]

private theorem profile_first_mono {p : Perm (Fin n)} {w : Fin n → β} {i k : Fin n}
    (h : profile p w i ≤ profile p w k) : w i ≤ w k := by
  rcases h.eq_or_lt with he | hl
  · simpa only [profile_at_zero] using (congrFun he 0).le
  · obtain ⟨j, hbefore, hj⟩ := hl
    by_cases hz : j = 0
    · subst j
      simpa only [profile_at_zero] using hj.le
    · have hj0 : (0 : Fin n) < j := Fin.pos_iff_ne_zero.mpr hz
      simpa only [profile_at_zero] using (hbefore 0 hj0).le

private theorem profile_shift_lt {p : Perm (Fin n)} {w : Fin n → β} {i k : Fin n}
    (hl : profile p w i < profile p w k) (he : w i = w k) :
    profile p w (p i) < profile p w (p k) := by
  obtain ⟨j, hbefore, hj⟩ := hl
  have hj0 : 0 < j.val := by
    by_contra! hz
    have hzero : j = 0 := Fin.ext (by simpa using hz)
    exact he.not_lt (by simpa only [hzero, profile_at_zero] using hj)
  let j' : Fin n := ⟨j.val - 1, by omega⟩
  have hstep (x : Fin n) (a b : Fin n) (hab : a.val + 1 = b.val) :
      profile p w (p x) a = profile p w x b := by
    rw [profile_at, profile_at, ← hab, pow_succ, mul_apply]
  have hnext : j'.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
  refine ⟨j', ?_, ?_⟩
  · intro b hb
    have hblt : b.val < j'.val := hb
    let b' : Fin n := ⟨b.val + 1, by omega⟩
    have hbj : b' < j := by change b.val + 1 < j.val; omega
    simpa only [hstep i b b' rfl, hstep k b b' rfl] using hbefore b' hbj
  · simpa only [hstep i j' j hnext, hstep k j' j hnext] using hj

omit [NeZero n] in
private theorem cycle_pow_size {p : Perm (Fin n)} (h : p.IsCycleOn Set.univ) :
    p ^ n = 1 := by
  have h' : p.IsCycleOn (Finset.univ : Finset (Fin n)) := by simpa using h
  apply Equiv.ext
  intro x
  simpa using h'.pow_card_apply (a := x) (by simp)

/-- A full cycle whose labels are in nondecreasing order and whose action is increasing inside
each label has its positions in strict lexicographic order of their itineraries. -/
theorem profile_strictMono {p : Perm (Fin n)} {w : Fin n → β}
    (hc : p.IsCycleOn Set.univ) (hm : Monotone w) (hb : WithinBlock p w) :
    StrictMono (profile p w) := by
  have hi : Function.Injective (profile p w) := by
    intro x y he
    apply blocks_distinguish_orbit_points hc hb
    funext t
    let j : Fin n := ⟨t % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
    simpa only [profile_at, j, ← pow_eq_pow_mod t (cycle_pow_size hc)] using congrFun he j
  intro x y hxy
  apply lt_of_not_ge
  intro hl
  have hl' : profile p w y < profile p w x :=
    lt_of_le_of_ne hl (fun he => hxy.ne (hi he.symm))
  obtain ⟨j, he, hj⟩ := hl'
  have forward (k : ℕ) (hk : k ≤ j.val) : (p ^ k) x < (p ^ k) y := by
    induction k with
    | zero => simpa using hxy
    | succ k ih =>
      let z : Fin n := ⟨k, by omega⟩
      have hz : z < j := by change k < j.val; omega
      simpa only [pow_succ', mul_apply] using hb (ih (by omega)) (he z hz).symm
  exact (not_lt_of_ge (hm (forward j.val le_rfl).le)) hj

theorem pow_rotate (k : ℕ) (i : Fin n) :
    (finRotate n ^ k) i = Fin.ofNat n (i.val + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, finRotate_apply]
    change Fin.ofNat n (i.val + k) + Fin.ofNat n 1 = _
    rw [Fin.ofNat_add]
    apply Fin.ext
    simp only [Fin.val_ofNat]
    rw [Nat.add_mod_mod, Nat.add_assoc]

private theorem cycle_rotate : (finRotate n).IsCycleOn Set.univ := by
  refine ⟨(finRotate n).bijOn (by simp), ?_⟩
  intro a _ b _
  have fromZero (x : Fin n) : (finRotate n).SameCycle 0 x := by
    refine ⟨(x.val : ℤ), ?_⟩
    rw [zpow_natCast, pow_rotate, Fin.val_zero, zero_add, Fin.ofNat_val_eq_self]
  exact (fromZero a).symm.trans (fromZero b)

private noncomputable def orbitPerm (p : Perm (Fin n)) (h : p.IsCycleOn Set.univ) (a : Fin n) :
    Perm (Fin n) := by
  have hc : p.IsCycleOn (Finset.univ : Finset (Fin n)) := by simpa using h
  refine Equiv.ofBijective (fun i => (p ^ i.val) a) ⟨?_, ?_⟩
  · intro i j he
    apply Fin.ext
    exact hc.injOn_pow_apply (a := a) (by simp) (by simp) (by simp) he
  · intro y
    obtain ⟨t, ht, ht'⟩ := hc.exists_pow_eq (a := a) (b := y) (by simp) (by simp)
    exact ⟨⟨t, by simpa using ht⟩, ht'⟩

omit [NeZero n] in
private theorem orbitPerm_apply (p : Perm (Fin n)) (h : p.IsCycleOn Set.univ) (a i : Fin n) :
    orbitPerm p h a i = (p ^ i.val) a := rfl

private theorem orbitPerm_zero (p : Perm (Fin n)) (h : p.IsCycleOn Set.univ) (a : Fin n) :
    orbitPerm p h a 0 = a := by simp [orbitPerm_apply]

private theorem orbitPerm_rotate (p : Perm (Fin n)) (h : p.IsCycleOn Set.univ) (a i : Fin n) :
    orbitPerm p h a (finRotate n i) = p (orbitPerm p h a i) := by
  have hrot : (finRotate n i).val = (i.val + 1) % n := by
    rw [← pow_one (finRotate n), pow_rotate, Fin.val_ofNat]
  rw [orbitPerm_apply, hrot, ← pow_eq_pow_mod _ (cycle_pow_size h), pow_succ', mul_apply,
    orbitPerm_apply]

private theorem orbitPerm_z (p : Perm (Fin n)) (h : p.IsCycleOn Set.univ) (a i : Fin n) (k : ℕ) :
    orbitPerm p h a ((finRotate n ^ k) i) = (p ^ k) (orbitPerm p h a i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, orbitPerm_rotate, ih, pow_succ', mul_apply]


/-- Primitive fixed-content words. The reference block tuple records the required multiset. -/
abbrev PrimitiveWords (block : Fin n → β) :=
  {w : Fin n → β // (List.ofFn w).Perm (List.ofFn block) ∧
    Function.Injective (profile (finRotate n) w)}

/-- A full cycle with a distinguished index and with all descents at block boundaries. -/
abbrev RootedCycles (block : Fin n → β) :=
  {pa : Perm (Fin n) × Fin n // pa.1.IsCycleOn Set.univ ∧ WithinBlock pa.1 block}

private noncomputable def wordOrder {block : Fin n → β} (w : PrimitiveWords block) : Perm (Fin n) :=
  Tuple.sort (profile (finRotate n) w.val)

omit [NeZero n] in
private theorem wordOrder_strictMono {block : Fin n → β} (w : PrimitiveWords block) :
    StrictMono (profile (finRotate n) w.val ∘ wordOrder w) :=
  (Tuple.monotone_sort _).strictMono_of_injective (w.property.2.comp (wordOrder w).injective)

private theorem wordOrder_content {block : Fin n → β} (hm : Monotone block)
    (w : PrimitiveWords block) : w.val ∘ wordOrder w = block := by
  have hsorted : Monotone (w.val ∘ wordOrder w) :=
    fun _ _ h => profile_first_mono (p := finRotate n) (w := w.val)
      ((wordOrder_strictMono w).monotone h)
  apply List.ofFn_injective
  exact List.Perm.eq_of_sortedLE hsorted.sortedLE_ofFn hm.sortedLE_ofFn
    (((wordOrder w).ofFn_comp_perm _).trans w.property.1)

private noncomputable def rootedOfWord {block : Fin n → β} (hm : Monotone block)
    (w : PrimitiveWords block) : RootedCycles block := by
  let σ := wordOrder w
  refine ⟨(σ⁻¹ * finRotate n * σ, σ.symm 0), ?_, ?_⟩
  · simpa using cycle_rotate.conj (g := σ⁻¹)
  · intro i j hij he
    have hc := wordOrder_content hm w
    have he' : w.val (σ i) = w.val (σ j) := by
      change (w.val ∘ wordOrder w) i = (w.val ∘ wordOrder w) j
      rw [hc, he]
    have hl := profile_shift_lt (wordOrder_strictMono w hij) he'
    apply (wordOrder_strictMono w).lt_iff_lt.mp
    change profile (finRotate n) w.val (σ ((σ⁻¹ * finRotate n * σ) i)) <
      profile (finRotate n) w.val (σ ((σ⁻¹ * finRotate n * σ) j))
    simp only [mul_apply]
    change profile (finRotate n) w.val (σ (σ.symm (finRotate n (σ i)))) <
      profile (finRotate n) w.val (σ (σ.symm (finRotate n (σ j))))
    simpa only [apply_symm_apply] using hl

omit [LinearOrder β] in
private theorem conjugate_profile {p : Perm (Fin n)} (hc : p.IsCycleOn Set.univ)
    (a i : Fin n) (b : Fin n → β) :
    profile (finRotate n) (b ∘ orbitPerm p hc a) i = profile p b (orbitPerm p hc a i) := by
  funext j
  rw [profile_at, profile_at, Function.comp_apply, orbitPerm_z]

private noncomputable def wordOfRooted {block : Fin n → β} (hm : Monotone block)
    (pa : RootedCycles block) : PrimitiveWords block := by
  let e := orbitPerm pa.val.1 pa.property.1 pa.val.2
  refine ⟨block ∘ e, e.ofFn_comp_perm _, ?_⟩
  intro i j he
  rw [conjugate_profile, conjugate_profile] at he
  exact e.injective ((profile_strictMono pa.property.1 hm pa.property.2).injective he)

private theorem orbitPerm_conjugate_rotate (σ : Perm (Fin n))
    (hc : (σ⁻¹ * finRotate n * σ).IsCycleOn Set.univ) :
    orbitPerm (σ⁻¹ * finRotate n * σ) hc (σ.symm 0) = σ.symm := by
  apply Equiv.ext
  intro i
  have hpow : (σ⁻¹ * finRotate n * σ) ^ i.val = σ⁻¹ * finRotate n ^ i.val * σ := by
    simpa using (conj_pow (a := σ⁻¹) (b := finRotate n) (i := i.val))
  rw [orbitPerm_apply, hpow]
  simp [mul_apply, pow_rotate]

private theorem orbitPerm_conjugate (p : Perm (Fin n)) (hc : p.IsCycleOn Set.univ) (a : Fin n) :
    orbitPerm p hc a * finRotate n * (orbitPerm p hc a)⁻¹ = p := by
  apply Equiv.ext
  intro i
  simp only [mul_apply]
  rw [orbitPerm_rotate]
  simp

private theorem root_word_left {block : Fin n → β} (hm : Monotone block) (w : PrimitiveWords block) :
    wordOfRooted hm (rootedOfWord hm w) = w := by
  apply Subtype.ext
  let σ := wordOrder w
  let pa := rootedOfWord hm w
  have hc : (σ⁻¹ * finRotate n * σ).IsCycleOn Set.univ := pa.property.1
  change block ∘ orbitPerm (σ⁻¹ * finRotate n * σ) hc (σ.symm 0) = w.val
  rw [orbitPerm_conjugate_rotate σ hc]
  funext i
  have he := congrFun (wordOrder_content hm w) (σ.symm i)
  simpa [σ, Function.comp_def] using he.symm

private theorem root_word_right {block : Fin n → β} (hm : Monotone block) (pa : RootedCycles block) :
    rootedOfWord hm (wordOfRooted hm pa) = pa := by
  let e := orbitPerm pa.val.1 pa.property.1 pa.val.2
  let w := wordOfRooted hm pa
  have hProfiles : profile (finRotate n) w.val ∘ e.symm = profile pa.val.1 block := by
    funext i
    change profile (finRotate n) (block ∘ orbitPerm pa.val.1 pa.property.1 pa.val.2) (e.symm i) = _
    rw [conjugate_profile]
    change profile pa.val.1 block (e (e.symm i)) = _
    rw [e.apply_symm_apply]
  have hstrict : StrictMono (profile (finRotate n) w.val ∘ e.symm) := by
    rw [hProfiles]
    exact profile_strictMono pa.property.1 hm pa.property.2
  have hσ : wordOrder w = e.symm := by
    symm
    apply Tuple.eq_sort_iff.mpr
    exact ⟨hstrict.monotone, fun i j hij he => ((hstrict hij).ne he).elim⟩
  apply Subtype.ext
  change ((wordOrder w)⁻¹ * finRotate n * wordOrder w, (wordOrder w).symm 0) = pa.val
  rw [hσ]
  apply Prod.ext
  · change e * finRotate n * e⁻¹ = pa.val.1
    exact orbitPerm_conjugate pa.val.1 pa.property.1 pa.val.2
  · change e 0 = pa.val.2
    exact orbitPerm_zero pa.val.1 pa.property.1 pa.val.2


/-- Ranking primitive rotations is a bijection to full cycles with no within-block descents,
together with a choice of the index of the initial letter. -/
@[no_expose] noncomputable def primitiveWordsEquivRootedCycles {block : Fin n → β} (hm : Monotone block) :
    PrimitiveWords block ≃ RootedCycles block where
  toFun := rootedOfWord hm
  invFun := wordOfRooted hm
  left_inv := root_word_left hm
  right_inv := root_word_right hm

/-- Remove the marked root from the bijection by the factor equal to the word length. -/
theorem primitiveWords_count {block : Fin n → β} (hm : Monotone block) :
    Nat.card (PrimitiveWords block) =
      n * Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ WithinBlock p block} := by
  let roots : RootedCycles block ≃
      {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ WithinBlock p block} × Fin n :=
    { toFun := fun pa => (⟨pa.val.1, pa.property⟩, pa.val.2)
      invFun := fun qa => ⟨(qa.1.val, qa.2), qa.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((primitiveWordsEquivRootedCycles hm).trans roots), Nat.card_prod]
  simp [Nat.mul_comm]


/-- For size at least two, a full orbit is equivalent to the usual singleton cycle type. -/
theorem fullCycle_iff_cycleType (hn : 2 ≤ n) (p : Perm (Fin n)) :
    p.IsCycleOn Set.univ ↔ p.cycleType = {n} := by
  have hr := cycleType_finRotate_of_le hn
  constructor
  · intro hp
    rw [← orbitPerm_conjugate p hp 0, cycleType_conj, hr]
  · intro hp
    obtain ⟨σ, hσ⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hr.trans hp.symm))
    rw [← hσ]
    simpa using cycle_rotate.conj (g := σ)

/-- All words with the multiset of a reference block tuple. -/
abbrev Words (block : Fin n → β) := {w : Fin n → β // (List.ofFn w).Perm (List.ofFn block)}

omit [NeZero n] in
private theorem sort_content {block : Fin n → β} (hm : Monotone block) (w : Words block) :
    w.val ∘ Tuple.sort w.val = block := by
  apply List.ofFn_injective
  exact List.Perm.eq_of_sortedLE
    (Tuple.monotone_sort w.val).sortedLE_ofFn hm.sortedLE_ofFn
    (((Tuple.sort w.val).ofFn_comp_perm _).trans w.property)

omit [NeZero n] in
/-- Stable sorting bijects fixed-content words to permutations with no descents inside blocks. -/
@[no_expose] noncomputable def wordsEquivIncreasingOnBlocks {block : Fin n → β} (hm : Monotone block) :
    Words block ≃ {p : Perm (Fin n) // WithinBlock p block} where
  toFun w := by
    refine ⟨Tuple.sort w.val, ?_⟩
    intro i j hij he
    apply (Tuple.eq_sort_iff.mp rfl).2 i j hij
    change (w.val ∘ Tuple.sort w.val) i = (w.val ∘ Tuple.sort w.val) j
    rw [sort_content hm w, he]
  invFun p := ⟨block ∘ p.val.symm, Equiv.Perm.ofFn_comp_perm p.val.symm block⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    have he := congrFun (sort_content hm w) ((Tuple.sort w.val).symm i)
    simpa [Function.comp_def] using he.symm
  right_inv p := by
    apply Subtype.ext
    symm
    apply Tuple.eq_sort_iff.mpr
    have he : (block ∘ p.val.symm) ∘ p.val = block := by
      funext i
      simp
    exact ⟨he.symm ▸ hm, fun i j hij h => p.property hij
      (show block i = block j from he ▸ h)⟩

end FiniteWords

section Cuts

open Finset
variable {n : ℕ}

/-- The block number of a position, with cut coordinates starting at one. -/
def cutColor (cuts : Finset ℕ) (i : Fin n) : ℕ :=
  (cuts.filter (· ≤ i.val)).card

theorem cutColor_monotone (cuts : Finset ℕ) : Monotone (cutColor (n := n) cuts) := by
  intro i j hij
  apply card_le_card
  intro k hk
  obtain ⟨hkc, hki⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hkc, hki.trans hij⟩

private theorem cutColor_adjacent_iff {cuts : Finset ℕ} {i j : Fin n}
    (hij : j.val = i.val + 1) : cutColor cuts i = cutColor cuts j ↔ j.val ∉ cuts := by
  have hsub : cuts.filter (· ≤ i.val) ⊆ cuts.filter (· ≤ j.val) := by
    intro k hk
    obtain ⟨hkc, hki⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hkc, by omega⟩
  constructor
  · intro he hm
    have heq := eq_of_subset_of_card_le hsub (le_of_eq he.symm)
    have hmem : j.val ∈ cuts.filter (· ≤ j.val) := mem_filter.mpr ⟨hm, le_rfl⟩
    rw [← heq] at hmem
    have hj := (mem_filter.mp hmem).2
    omega
  · intro h
    apply congrArg Finset.card
    refine subset_antisymm hsub ?_
    intro k hk
    obtain ⟨hkc, hkj⟩ := mem_filter.mp hk
    have hkne : k ≠ j.val := fun he => h (he ▸ hkc)
    exact mem_filter.mpr ⟨hkc, by omega⟩

/-- The descents of a permutation at their one-based positions are contained in the cuts. -/
def DescentsWithin (p : Perm (Fin n)) (cuts : Finset ℕ) : Prop :=
  ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → p j < p i → j.val ∈ cuts

theorem withinBlock_cutColor_iff (cuts : Finset ℕ) (p : Perm (Fin n)) :
    WithinBlock p (cutColor cuts) ↔ DescentsWithin p cuts := by
  constructor
  · intro hb i j hij hd
    by_contra! hj
    have hab : i < j := by change i.val < j.val; omega
    exact hd.not_gt (hb hab ((cutColor_adjacent_iff hij).mpr hj))
  · intro h i j hij hblock
    have hij' : i.val < j.val := hij
    let value (k : ℕ) (hk : i.val + k ≤ j.val) : Fin n := ⟨i.val + k, by omega⟩
    have steps (k : ℕ) (hk : i.val + k ≤ j.val) : p i ≤ p (value k hk) := by
      induction k with
      | zero =>
        have he : value 0 hk = i := Fin.ext (by simp [value])
        simp [he]
      | succ k ih =>
        let x := value k (by omega)
        let y := value (k + 1) hk
        have hxy : y.val = x.val + 1 := by simp [x, y, value, Nat.add_assoc]
        have hix : i ≤ x := by change i.val ≤ i.val + k; omega
        have hyj : y ≤ j := hk
        have hxy' : x ≤ y := by change x.val ≤ y.val; omega
        have he : cutColor cuts x = cutColor cuts y := by
          apply le_antisymm (cutColor_monotone cuts hxy')
          exact (cutColor_monotone cuts hyj).trans
            ((le_of_eq hblock.symm).trans (cutColor_monotone cuts hix))
        have hno : ¬ p y < p x := fun hd => (cutColor_adjacent_iff hxy).mp he (h hxy hd)
        exact (ih (by omega)).trans (le_of_not_gt hno)
    have hle : i.val + (j.val - i.val) ≤ j.val := by omega
    have hj : value (j.val - i.val) hle = j := by
      apply Fin.ext
      change i.val + (j.val - i.val) = j.val
      omega
    exact lt_of_le_of_ne (hj ▸ steps _ hle) (fun he => hij.ne (p.injective he))

/-- The number of primitive words with the run sizes determined by the cuts equals the length
times the number of full cycles whose descents are contained in those cuts. -/
theorem primitiveWords_count_cuts [NeZero n] (cuts : Finset ℕ) :
    Nat.card (PrimitiveWords (cutColor (n := n) cuts)) =
      n * Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ DescentsWithin p cuts} := by
  let e : {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ WithinBlock p (cutColor cuts)} ≃
      {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ DescentsWithin p cuts} :=
    { toFun := fun p =>
        ⟨p.val, p.property.1, (withinBlock_cutColor_iff cuts p.val).mp p.property.2⟩
      invFun := fun p =>
        ⟨p.val, p.property.1, (withinBlock_cutColor_iff cuts p.val).mpr p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [primitiveWords_count (cutColor_monotone cuts), Nat.card_congr e]

/-- The corresponding unrestricted word count gives the ordinary descent-containment count. -/
theorem words_count_cuts (cuts : Finset ℕ) :
    Nat.card (Words (cutColor (n := n) cuts)) =
      Nat.card {p : Perm (Fin n) // DescentsWithin p cuts} := by
  let e : {p : Perm (Fin n) // WithinBlock p (cutColor cuts)} ≃
      {p : Perm (Fin n) // DescentsWithin p cuts} :=
    { toFun := fun p => ⟨p.val, (withinBlock_cutColor_iff cuts p.val).mp p.property⟩
      invFun := fun p => ⟨p.val, (withinBlock_cutColor_iff cuts p.val).mpr p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr ((wordsEquivIncreasingOnBlocks (cutColor_monotone cuts)).trans e)

end Cuts

#print axioms primitiveWordsEquivRootedCycles
#print axioms primitiveWords_count_cuts
#print axioms words_count_cuts

end KiwiLean.Wave50_8Necklace
