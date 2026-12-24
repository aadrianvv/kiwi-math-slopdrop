module

public import KiwiLean.P26a.ModTwoHomology
public import Mathlib.Data.ZMod.Basic

public section

/-!
# Oriented incidence matrices of the augmented chain complex

Faces are indexed by cardinality, including the empty face. A numbering
of the vertices determines incidence signs. In a double boundary the two
intermediate faces have opposite signs.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Chains

open Matrix

variable {V : Type*} {Δ : Complex V} {k : ℕ}

@[ext] structure Face (Δ : Complex V) (k : ℕ) where
  val : Finset V
  face : Δ.face val
  card : val.card = k

noncomputable instance [Fintype V] : Fintype (Face Δ k) :=
  Fintype.ofInjective Face.val (fun _ _ => Face.ext)

variable [DecidableEq V] (o : V → ℕ)

@[expose] def sign (s : Finset V) (v : V) : ℤ :=
  (-1) ^ (s.filter fun x => o x < o v).card

@[expose] def entry (s t : Finset V) : ℤ :=
  if s ⊆ t then ∑ v ∈ t \ s, sign o s v else 0

@[expose] def boundary (Δ : Complex V) (k : ℕ) : Matrix (Face Δ k) (Face Δ (k+1)) ℤ :=
  Matrix.of fun s t => entry o s.val t.val

theorem entry_insert {s : Finset V} {a : V} (ha : a ∉ s) :
    entry o s (insert a s) = sign o s a := by
  rw [entry, ite_eq_left (Finset.subset_insert _ _), Finset.insert_sdiff_of_notMem _ ha]
  simp

omit [DecidableEq V] in
theorem sign_mod_two (s : Finset V) (a : V) : (sign o s a : ZMod 2) = 1 := by
  have eq : (-1 : ZMod 2) = 1 := by decide
  simp only [sign, Int.cast_pow, Int.cast_neg, Int.cast_one, eq, one_pow]

theorem single {s t : Finset V} (sub : s ⊆ t) (h : s.card+1=t.card) :
    ∃ a, a ∉ s ∧ t = insert a s := by
  obtain ⟨a,ht,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < t.card by omega)
  exact ⟨a, hs, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ht,sub⟩) (by rw [Finset.card_insert_of_notMem hs, h])).symm⟩

private theorem cancel_aux {s : Finset V} {a b : V} (ha : a ∉ s) (h : o a < o b) :
    sign o s a * sign o (insert a s) b + sign o s b * sign o (insert b s) a = 0 := by
  have hn : a ∉ s.filter (fun x => o x < o b) := fun he => ha (Finset.mem_filter.mp he).1
  simp only [sign, Finset.filter_insert, ite_eq_left h, ite_eq_right h.not_gt,
    Finset.card_insert_of_notMem hn, pow_succ]
  ring

theorem cancel (inj : Function.Injective o) {s : Finset V} {a b : V} (ha : a ∉ s)
    (hb : b ∉ s) (ne : a ≠ b) :
    sign o s a * sign o (insert a s) b + sign o s b * sign o (insert b s) a = 0 := by
  rcases lt_or_gt_of_ne (inj.ne ne) with h | h
  · exact cancel_aux o ha h
  · rw [add_comm]; exact cancel_aux o hb h

variable [Fintype V]

theorem boundary_sq (inj : Function.Injective o) (Δ : Complex V) (k : ℕ) :
    boundary o Δ k * boundary o Δ (k+1) = 0 := by
  ext s u
  change ∑ t : Face Δ (k+1), entry o s.val t.val * entry o t.val u.val = 0
  by_cases sub : s.val ⊆ u.val
  · have size : (u.val \ s.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset sub, u.card, s.card]
      omega
    obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp size
    have ha : a ∈ u.val ∧ a ∉ s.val := Finset.mem_sdiff.mp (by rw [eq]; simp)
    have hb : b ∈ u.val ∧ b ∉ s.val := Finset.mem_sdiff.mp (by rw [eq]; simp)
    let A : Face Δ (k+1) := ⟨insert a s.val,
      Δ.down (Finset.insert_subset_iff.mpr ⟨ha.1,sub⟩) u.face,
      by rw [Finset.card_insert_of_notMem ha.2, s.card]⟩
    let B : Face Δ (k+1) := ⟨insert b s.val,
      Δ.down (Finset.insert_subset_iff.mpr ⟨hb.1,sub⟩) u.face,
      by rw [Finset.card_insert_of_notMem hb.2, s.card]⟩
    have diff : A ≠ B := by
      intro he
      have mem : a ∈ B.val := he ▸ (show a ∈ A.val from Finset.mem_insert_self _ _)
      exact ha.2 ((Finset.mem_insert.mp mem).resolve_left ne)
    have both : u.val = insert a (insert b s.val) := by
      have h := Finset.sdiff_union_of_subset sub
      rw [eq, Finset.insert_union, Finset.singleton_union] at h
      exact h.symm
    rw [Finset.sum_eq_add A B diff _ (by simp) (by simp)]
    · have hA : entry o A.val u.val = sign o A.val b := by
        rw [both, Finset.insert_comm]
        exact entry_insert _ (show b ∉ insert a s.val by simp [ne.symm,hb.2])
      have hB : entry o B.val u.val = sign o B.val a := by
        rw [both]
        exact entry_insert _ (show a ∉ insert b s.val by simp [ne,ha.2])
      rw [hA, hB]
      simp only [A, B, entry_insert o ha.2, entry_insert o hb.2]
      exact cancel o inj ha.2 hb.2 ne
    · intro t _ ht
      by_cases h : s.val ⊆ t.val
      · by_cases g : t.val ⊆ u.val
        · obtain ⟨x, hx, ex⟩ := single h (by rw [s.card,t.card])
          have mem : x ∈ u.val \ s.val := Finset.mem_sdiff.mpr
            ⟨g (by rw [ex]; exact Finset.mem_insert_self _ _),hx⟩
          rw [eq, Finset.mem_insert, Finset.mem_singleton] at mem
          rcases mem with rfl | rfl
          · exact (ht.1 (Face.ext ex)).elim
          · exact (ht.2 (Face.ext ex)).elim
        · simp [entry, g]
      · simp [entry, h]
  · apply Finset.sum_eq_zero
    intro t _
    by_cases h : s.val ⊆ t.val
    · have g : ¬ t.val ⊆ u.val := fun e => sub (h.trans e)
      simp [entry, g]
    · simp [entry, h]

#print axioms boundary_sq

end KiwiLean.P26a.FaceRing.Chains
