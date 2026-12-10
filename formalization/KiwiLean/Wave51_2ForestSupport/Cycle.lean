import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace KiwiLean.Wave51_2

/-- The minimum of the n preceding heights, indexed backwards from t-1. -/
def past (S : ℤ → ℤ) (n : ℕ) (t : ℤ) : Finset ℤ :=
  (Finset.range n).image (fun j : ℕ => S (t - 1 - j))

theorem mem_past (S : ℤ → ℤ) (n : ℕ) (t x : ℤ) :
    x ∈ past S n t ↔ ∃ j : ℕ, j < n ∧ x = S (t - 1 - j) := by
  simp only [past, Finset.mem_image, Finset.mem_range, eq_comm]

theorem past_ne (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) :
    (past S n t).Nonempty := by
  exact ⟨S (t - 1 - (0 : ℕ)), (mem_past S n t _).2 ⟨0, hn, rfl⟩⟩

def low (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) : ℤ :=
  (past S n t).min' (past_ne S n hn t)

theorem low_le (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (t x : ℤ)
    (hx : x ∈ past S n t) : low S n hn t ≤ x :=
  Finset.min'_le _ _ hx

theorem low_mem (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) :
    low S n hn t ∈ past S n t :=
  Finset.min'_mem _ _

theorem low_shift (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hper : ∀ q, S (q + n) = S q - m) :
    low S n hn (t+n) = low S n hn t - m := by
  apply le_antisymm
  · obtain ⟨j, hj, he⟩ := (mem_past S n t _).1 (low_mem S n hn t)
    apply low_le
    refine (mem_past S n (t+n) _).2 ⟨j,hj,?_⟩
    rw [he, show t + ↑n - 1 - ↑j = (t - 1 - ↑j) + n by ring, hper]
  · obtain ⟨j, hj, he⟩ := (mem_past S n (t+n) _).1 (low_mem S n hn (t+n))
    rw [he, show t + ↑n - 1 - ↑j = (t - 1 - ↑j) + n by ring, hper]
    exact sub_le_sub_right (low_le S n hn t _ ((mem_past S n t _).2 ⟨j,hj,rfl⟩)) _

theorem low_succ (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hm : 0 ≤ m) (hper : ∀ q, S (q + n) = S q - m) :
    low S n hn (t+1) = min (low S n hn t) (S t) := by
  apply le_antisymm
  · apply le_min
    · obtain ⟨j,hj,he⟩ := (mem_past S n t _).1 (low_mem S n hn t)
      rw [he]
      by_cases hs : j+1 < n
      · apply low_le
        refine (mem_past S n (t+1) _).2 ⟨j+1,hs,?_⟩
        push_cast
        congr 1
        ring
      · have hjn : (j : ℤ)+1 = n := by omega
        have hidx : t - 1 - (j : ℤ) = t - n := by omega
        have hp := hper (t - n)
        rw [sub_add_cancel] at hp
        have hb := low_le S n hn (t+1) (S t)
          ((mem_past S n (t+1) _).2 ⟨0,hn,by simp⟩)
        rw [hidx]
        omega
    · exact low_le S n hn (t+1) _ ((mem_past S n (t+1) _).2 ⟨0,hn,by simp⟩)
  · obtain ⟨j,hj,he⟩ := (mem_past S n (t+1) _).1 (low_mem S n hn (t+1))
    rw [he]
    cases j with
    | zero => simpa only [Nat.cast_zero, sub_zero, add_sub_cancel_right] using (min_le_right (low S n hn t) (S t))
    | succ j =>
      have hidx : t + 1 - 1 - (j.succ : ℤ) = t - 1 - (j : ℤ) := by push_cast; ring
      rw [hidx]
      exact (min_le_left _ _).trans
        (low_le S n hn t _ ((mem_past S n t _).2 ⟨j, by omega,rfl⟩))

theorem drop_indicator (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hm : 0 ≤ m) (hper : ∀ q, S (q + n) = S q - m)
    (hstep : ∀ q, S (q-1) - 1 ≤ S q) :
    low S n hn t - low S n hn (t+1) = if S t < low S n hn t then 1 else 0 := by
  rw [low_succ S n hn m t hm hper]
  have h := low_le S n hn t (S (t-1))
    ((mem_past S n t _).2 ⟨0,hn,by simp⟩)
  have hs := hstep t
  split_ifs with hb
  · rw [min_eq_right (le_of_lt hb)]
    omega
  · rw [min_eq_left (le_of_not_gt hb)]
    simp

theorem telescopes (F : ℤ → ℤ) (t : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (F (t+j) - F (t+j+1)) = F t - F (t+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [← add_assoc]
    ring

theorem count_good (S : ℤ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hm : 0 ≤ m) (hper : ∀ q, S (q + n) = S q - m)
    (hstep : ∀ q, S (q-1) - 1 ≤ S q) :
    (∑ j ∈ Finset.range n, if S (t+j) < low S n hn (t+j) then (1 : ℤ) else 0) = m := by
  simp_rw [← drop_indicator S n hn m _ hm hper hstep]
  rw [telescopes, low_shift S n hn m t hper]
  ring

def partialSum (a : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a i

theorem prefix_succ (a : ℕ → ℤ) (k : ℕ) :
    partialSum a (k+1) = partialSum a k + a k := Finset.sum_range_succ a k

def walk (a : ℕ → ℤ) (n : ℕ) (t : ℤ) : ℤ :=
  partialSum a (t % n).toNat + (t / n) * partialSum a n

theorem walk_period (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) :
    walk a n (t+n) = walk a n t + partialSum a n := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have q : (t + (n : ℤ)) / n = t / n + 1 := by
    simpa using (Int.add_mul_ediv_right t (1 : ℤ) (ne_of_gt hp))
  simp only [walk, Int.add_emod_right, q]
  ring

theorem walk_step (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) :
    walk a n (t+1) = walk a n t + a (t % n).toNat := by
  let r := t % (n : ℤ)
  let q := t / (n : ℤ)
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hr : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hn')
  have hlt : r < n := Int.emod_lt_of_pos _ hn'
  have hdecomp : r + (n : ℤ) * q = t := Int.emod_add_mul_ediv t n
  have case1 (h : r + 1 < n) :
      (t+1) % (n : ℤ) = r+1 ∧ (t+1) / (n : ℤ) = q := by
    have eqn : t+1 = (r+1) + q * n := by linarith
    rw [eqn, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) h,
      Int.add_mul_ediv_right _ _ (ne_of_gt hn'), Int.ediv_eq_zero_of_lt (by omega) h, zero_add]
    exact ⟨rfl,rfl⟩
  by_cases h : r + 1 < n
  · obtain ⟨hs,hq⟩ := case1 h
    have hc : (r+1).toNat = r.toNat + 1 := by omega
    simp only [walk, hs,hq,hc,prefix_succ]
    change partialSum a r.toNat + a r.toNat + q * partialSum a n = _
    change _ = partialSum a r.toNat + q * partialSum a n + a r.toNat
    ring
  · have he : r+1 = n := by omega
    have eqn : t+1 = (q+1) * n := by linarith
    have hs : (t+1) % (n : ℤ) = 0 := by rw [eqn, Int.mul_emod_left]
    have hq : (t+1) / (n : ℤ) = q+1 := by rw [eqn, Int.mul_ediv_cancel _ (ne_of_gt hn')]
    have hrn : r.toNat + 1 = n := by omega
    simp only [walk,hs,hq,Int.toNat_zero]
    change partialSum a 0 + (q + 1) * partialSum a n =
      partialSum a r.toNat + q * partialSum a n + a r.toNat
    have hsplit := prefix_succ a r.toNat
    rw [hrn] at hsplit
    simp only [partialSum, Finset.sum_range_zero] at *
    linarith only [mul_add (partialSum a n) q 1, hsplit]

/-- A good cyclic endpoint is a strict low relative to its whole preceding turn. -/
def GoodEndpoint (a : ℕ → ℤ) (n : ℕ) (t : ℤ) : Prop :=
  ∀ j : ℕ, j < n → walk a n t < walk a n (t-1-j)

theorem count_good_endpoints (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hm : 0 ≤ m) (htotal : partialSum a n = -m) (ha : ∀ i < n, -1 ≤ a i) :
    (∑ j ∈ Finset.range n, @ite ℤ (GoodEndpoint a n (t+j))
      (Classical.propDecidable _) 1 0) = m := by
  classical
  have hs (x : ℤ) : walk a n (x - 1) - 1 ≤ walk a n x := by
    have h := walk_step a n hn (x-1)
    rw [sub_add_cancel] at h
    have H : ((x-1) % (n : ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos (x-1) (show (0 : ℤ) < n by exact_mod_cast hn)
      omega
    have := ha _ H
    linarith
  have hp (x : ℤ) : walk a n (x+n) = walk a n x - m := by
    rw [walk_period a n hn, htotal, sub_eq_add_neg]
  have equivalence (u : ℤ) :
      GoodEndpoint a n u ↔ walk a n u < low (walk a n) n hn u := by
    constructor
    · intro H
      obtain ⟨j,hj,he⟩ := (mem_past (walk a n) n u _).1 (low_mem (walk a n) n hn u)
      rw [he]
      exact H j hj
    · intro H j hj
      exact H.trans_le (low_le (walk a n) n hn u _ ((mem_past (walk a n) n u _).2 ⟨j,hj,rfl⟩))
  simp_rw [equivalence]
  exact count_good (walk a n) n hn m t hm hp hs

def rotatedSum (a : ℕ → ℤ) (n : ℕ) (t : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, a ((t+i) % n).toNat

theorem walk_rotatedSum (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) (k : ℕ) :
    walk a n (t+k) = walk a n t + rotatedSum a n t k := by
  induction k with
  | zero => simp [rotatedSum]
  | succ k ih =>
    rw [rotatedSum, Finset.sum_range_succ]
    push_cast
    rw [← add_assoc, walk_step a n hn, ih]
    unfold rotatedSum
    ring

/-- With m open slots before reading, the rotation may not run out early. -/
def GoodRotation (a : ℕ → ℤ) (n : ℕ) (m t : ℤ) : Prop :=
  ∀ k : ℕ, k < n → 0 < m + rotatedSum a n t k

theorem full_rotatedSum (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (t : ℤ) :
    rotatedSum a n t n = partialSum a n := by
  have h := walk_rotatedSum a n hn t n
  rw [walk_period a n hn] at h
  omega

theorem goodRotation_iff (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (htotal : partialSum a n = -m) :
    GoodRotation a n m t ↔ GoodEndpoint a n (t+n) := by
  have hend : walk a n (t+n) = walk a n t - m := by
    rw [walk_period a n hn, htotal, sub_eq_add_neg]
  constructor
  · intro H j hj
    let k := n-1-j
    have hk : k < n := by dsimp [k]; omega
    have he : t + (n : ℤ) - 1 - (j : ℤ) = t + (k : ℤ) := by dsimp [k]; omega
    rw [hend, he, walk_rotatedSum a n hn]
    have := H k hk
    omega
  · intro H k hk
    let j := n-1-k
    have hj : j < n := by dsimp [j]; omega
    have he : t + (n : ℤ) - 1 - (j : ℤ) = t + (k : ℤ) := by dsimp [j]; omega
    have hb := H j hj
    rw [hend, he, walk_rotatedSum a n hn] at hb
    omega

theorem cycle_lemma (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (m t : ℤ)
    (hm : 0 ≤ m) (htotal : partialSum a n = -m) (ha : ∀ i < n, -1 ≤ a i) :
    (∑ j ∈ Finset.range n, @ite ℤ (GoodRotation a n m (t+j))
      (Classical.propDecidable _) 1 0) = m := by
  classical
  simp_rw [goodRotation_iff a n hn m _ htotal]
  have shift (j : ℕ) : t + (j : ℤ) + (n : ℤ) = t + n + j := by ring
  simp_rw [shift]
  exact count_good_endpoints a n hn m (t+n) hm htotal ha

/-- Indexed rotations count with multiplicity; no orbit-freeness premise. -/
theorem count_good_double {α ι : Type*} [Fintype α] [Fintype ι]
    (rotate : ι → Equiv.Perm α) (good : α → Prop) [DecidablePred good] (m : ℤ)
    (h : ∀ a : α, (∑ i : ι, if good (rotate i a) then (1 : ℤ) else 0) = m) :
    (Fintype.card ι : ℤ) * (∑ a : α, if good a then (1 : ℤ) else 0) =
      (Fintype.card α : ℤ) * m := by
  calc
    _ = ∑ _i : ι, (∑ a : α, if good a then (1 : ℤ) else 0) := by simp
    _ = ∑ i : ι, (∑ a : α, if good (rotate i a) then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Equiv.sum_comp (rotate i) (fun a => if good a then (1 : ℤ) else 0)).symm
    _ = ∑ a : α, (∑ i : ι, if good (rotate i a) then (1 : ℤ) else 0) := Finset.sum_comm
    _ = _ := by simp_rw [h]; simp

def degreeStep {n : ℕ} [NeZero n] (w : Fin n → ℤ) (k : ℕ) : ℤ :=
  w (Fin.ofNat n k)

def WordClass (n : ℕ) (h : List ℤ) :=
  {w : Fin n → ℤ // (List.ofFn w).Perm h}

instance (n : ℕ) (h : List ℤ) : Finite (WordClass n h) := by
  let f : WordClass n h → {l // l ∈ h.permutations.toFinset} :=
    fun w => ⟨List.ofFn w.val, by simpa [List.mem_permutations] using w.property⟩
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val he))

noncomputable instance (n : ℕ) (h : List ℤ) : Fintype (WordClass n h) :=
  Fintype.ofFinite _

def rotateWords {n : ℕ} [NeZero n] (h : List ℤ) (j : Fin n) :
    Equiv.Perm (WordClass n h) := by
  let e : Equiv.Perm (Fin n) := Equiv.addRight j
  let E : Equiv.Perm (Fin n → ℤ) :=
    { toFun := fun w => w ∘ e
      invFun := fun w => w ∘ e.symm
      left_inv := fun w => by funext i; simp [Function.comp_def]
      right_inv := fun w => by funext i; simp [Function.comp_def] }
  apply Equiv.subtypeEquiv E
  intro w
  exact ⟨fun h => (e.ofFn_comp_perm w).trans h,
         fun h => (e.ofFn_comp_perm w).symm.trans h⟩

theorem degreeStep_rotate {n : ℕ} [NeZero n] (h : List ℤ)
    (w : WordClass n h) (j : Fin n) (i : ℕ) :
    degreeStep (rotateWords h j w).val i =
      degreeStep w.val (((j : ℕ) + (i : ℤ)) % (n : ℤ)).toNat := by
  change degreeStep (w.val ∘ (Equiv.addRight j)) i = _
  have hcast : ((j : ℕ) + (i : ℤ)).toNat = (j : ℕ) + i := by omega
  rw [Int.toNat_emod (by positivity) (by positivity), hcast]
  unfold degreeStep
  simp only [Int.toNat_natCast, Function.comp_apply]
  have eqn : (Equiv.addRight j) (Fin.ofNat n i) =
      Fin.ofNat n (((j : ℕ) + i) % n) := by
    apply Fin.ext
    change ((Fin.ofNat n i + j : Fin n) : ℕ) = _
    simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_mod]
    rw [Nat.mod_add_mod, Nat.add_comm]
  rw [eqn]

theorem class_rotation_count {n : ℕ} [NeZero n] (h : List ℤ) (m : ℤ) (hm : 0 ≤ m)
    (hs : h.sum = -m) (ha : ∀ a ∈ h, -1 ≤ a) :
    (n : ℤ) * (∑ w : WordClass n h,
      @ite ℤ (GoodRotation (degreeStep w.val) n m 0) (Classical.propDecidable _) 1 0) =
      (Fintype.card (WordClass n h) : ℤ) * m := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let good (w : WordClass n h) := GoodRotation (degreeStep w.val) n m 0
  change (n : ℤ) * (∑ w, if good w then (1 : ℤ) else 0) = _
  conv_lhs => arg 1; rw [← Fintype.card_fin n]
  apply count_good_double (rotateWords h) good m
  intro w
  have hTotal : partialSum (degreeStep w.val) n = -m := by
    unfold partialSum
    rw [← Fin.sum_univ_eq_sum_range]
    rw [← hs, ← w.property.sum_eq, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    have he : Fin.ofNat n (i : ℕ) = i := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt])
    simp only [degreeStep, he]
  have hr (j : Fin n) : good (rotateWords h j w) ↔
      GoodRotation (degreeStep w.val) n m (j : ℕ) := by
    have hS (k : ℕ) :
        rotatedSum (degreeStep (rotateWords h j w).val) n 0 k =
          rotatedSum (degreeStep w.val) n (j : ℕ) k := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [zero_add, Int.toNat_emod (by positivity : 0 ≤ (i : ℤ))
        (by positivity : 0 ≤ (n : ℤ)), Int.toNat_natCast]
      rw [degreeStep_rotate, Int.natCast_emod]
      have e : (((j : ℕ) : ℤ) + (i : ℤ) % n) % n =
          (((j : ℕ) : ℤ) + (i : ℤ)) % n := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [e]
    unfold good GoodRotation
    simp_rw [hS]
  simp_rw [hr]
  let F (k : ℕ) : ℤ := if GoodRotation (degreeStep w.val) n m k then 1 else 0
  change (∑ j : Fin n, F j) = m
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [zero_add, F] using
    (cycle_lemma (degreeStep w.val) n hn m 0 hm hTotal (by
      intro i _
      apply ha
      apply w.property.mem_iff.mp
      exact List.mem_ofFn.mpr ⟨Fin.ofNat n i,rfl⟩))

end KiwiLean.Wave51_2
