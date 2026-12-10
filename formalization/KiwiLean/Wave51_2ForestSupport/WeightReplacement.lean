import KiwiLean.Wave51_2ForestSupport.WeightedTransfer
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace KiwiLean.Wave51_2

open Filter Topology

/-- All prefix-valid preorder words with fixed length and component count. -/
def SizeClass (n m : ℕ) := {w : List ℤ // w.length = n ∧ ForestWord m w}

theorem sum_positive_encoding (w : List ℤ) (hw : ∀ a ∈ w, -1 ≤ a) :
    (((w.map (fun x => (x+2).toNat)).sum : ℕ) : ℤ) = w.sum + 2 * w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ht]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ a+2)]
    ring

def sizeComposition (n m : ℕ) (w : SizeClass n m) : Composition (2*n-m) := by
  refine ⟨w.val.map (fun a => (a+2).toNat),?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have := w.property.2.1 a ha
    omega
  · have hb := sum_positive_encoding w.val w.property.2.1
    rw [w.property.1,w.property.2.2.1] at hb
    omega

theorem sizeComposition_inj (n m : ℕ) : Function.Injective (sizeComposition n m) := by
  intro x y he
  apply Subtype.ext
  have H := congrArg Composition.blocks he
  change x.val.map (fun a => (a+2).toNat) = y.val.map (fun a => (a+2).toNat) at H
  have hh (w : SizeClass n m) : List.map (fun j : ℕ => (j : ℤ)-2)
      (w.val.map (fun a => (a+2).toNat)) = w.val := by
    rw [List.map_map]
    nth_rw 2 [← List.map_id w.val]
    apply List.map_congr_left
    intro a ha
    have := w.property.2.1 a ha
    simp [Int.toNat_of_nonneg (by omega : 0 ≤ a+2)]
  rw [← hh x, ← hh y, H]

instance (n m : ℕ) : Finite (SizeClass n m) :=
  Finite.of_injective _ (sizeComposition_inj n m)

noncomputable instance (n m : ℕ) : Fintype (SizeClass n m) := Fintype.ofFinite _

theorem sizeClass_card_bound (n m : ℕ) : Nat.card (SizeClass n m) ≤ 4^n := by
  have H := Nat.card_le_card_of_injective (f := sizeComposition n m) (sizeComposition_inj n m)
  rw [Nat.card_eq_fintype_card (α := Composition (2*n-m)), composition_card] at H
  exact H.trans (by
    calc
      2^(2*n-m-1) ≤ 2^(2*n) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4^n := by rw [pow_mul]; rfl)

theorem word_with_histogram (h : List ℤ) (m : ℕ) (hm : 0 < m)
    (hn : 0 < h.length) (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    ∃ w : SizeClass h.length m, w.val.Perm h := by
  have H := blockCard_pos h m hm hn hs ha
  have HN : 0 < Nat.card (BlockClass m h) := by unfold qcard at H; exact_mod_cast H
  have HEx := (Nat.card_pos_iff.mp HN).1
  obtain ⟨b⟩ := HEx
  have HP := b.property.2.2
  have HV' : ForestWord m b.val.flatten := by
    have H := flatten_forest b.property.2.1
    rw [b.property.1] at H
    exact H
  exact ⟨⟨b.val.flatten,HP.length_eq,HV'⟩,HP⟩

def wordWeight (φ : ℤ → ℝ) (w : List ℤ) : ℝ := (w.map φ).prod

theorem wordWeight_nonneg (φ : ℤ → ℝ) (hφ : ∀ a, 0 ≤ φ a) (w : List ℤ) :
    0 ≤ wordWeight φ w := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih => exact mul_nonneg (hφ a) ih

theorem wordWeight_perm (φ : ℤ → ℝ) {v w : List ℤ} (h : v.Perm w) :
    wordWeight φ v = wordWeight φ w := (h.map φ).prod_eq

theorem wordWeight_append (φ : ℤ → ℝ) (v w : List ℤ) :
    wordWeight φ (v++w) = wordWeight φ v * wordWeight φ w := by
  simp [wordWeight]

theorem wordWeight_replicate (φ : ℤ → ℝ) (a : ℤ) (k : ℕ) :
    wordWeight φ (List.replicate k a) = φ a ^ k := by
  simp [wordWeight]

theorem split_symbol (a : ℤ) (h : List ℤ) (k : ℕ) (hk : k ≤ h.count a) :
    ∃ r : List ℤ, h.Perm (List.replicate k a ++ r) := by
  induction k generalizing h with
  | zero => exact ⟨h,by simp⟩
  | succ k ih =>
    have Hpos : 0 < h.count a := by omega
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.count_pos_iff.mp Hpos)
    have hperm := (List.getElem_cons_eraseIdx_perm hi).symm
    rw [he] at hperm
    have Hcount := hperm.count_eq a
    have Hk : k ≤ (h.eraseIdx i).count a := by simp at Hcount; omega
    obtain ⟨r,hr⟩ := ih (h.eraseIdx i) Hk
    exact ⟨r, by simpa [List.replicate_succ] using hperm.trans (hr.cons a)⟩

/-- Replace batches of d degree-j vertices by j degree-d vertices and d−j leaves. -/
theorem boost_word (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1)
    (w : List ℤ) (hw : ∀ a ∈ w, -1 ≤ a)
    (j d q : ℕ) (_hj : 0 < j) (hjd : j ≤ d)
    (hk : q*d ≤ w.count ((j : ℤ)-1))
    (B : ℝ) (hB : 0 ≤ B)
    (hboost : (B * φ ((j : ℤ)-1))^d ≤ φ ((d : ℤ)-1)^j) :
    ∃ v, v.length = w.length ∧ v.sum = w.sum ∧ (∀ a ∈ v, -1 ≤ a) ∧
      B^(q*d) * wordWeight φ w ≤ wordWeight φ v := by
  obtain ⟨r,hr⟩ := split_symbol ((j : ℤ)-1) w (q*d) hk
  let v := List.replicate (q*j) ((d : ℤ)-1) ++ List.replicate (q*(d-j)) (-1) ++ r
  have he : q*j + q*(d-j) = q*d := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hjd]
  have hsum : (q*j : ℕ) * ((d : ℤ)-1) + (q*(d-j) : ℕ) * (-1 : ℤ) =
      (q*d : ℕ) * ((j : ℤ)-1) := by
    push_cast [Nat.cast_sub hjd]
    ring
  refine ⟨v,?_,?_,?_,?_⟩
  · have H := hr.length_eq
    simpa [v,he,← add_assoc] using H.symm
  · have H := hr.sum_eq
    simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul] at H
    simpa only [v,List.sum_append,List.sum_replicate,nsmul_eq_mul, ← add_assoc,hsum] using H.symm
  · intro a ha
    simp only [v,List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · have he := List.eq_of_mem_replicate ha
      omega
    · have he := List.eq_of_mem_replicate ha
      omega
    · exact hw a (hr.mem_iff.mpr (List.mem_append_right _ ha))
  · rw [wordWeight_perm φ hr]
    simp only [v,wordWeight_append,wordWeight_replicate,h0,one_pow,mul_one]
    rw [← mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (wordWeight_nonneg φ hnn r)
    rw [Nat.mul_comm q d, pow_mul,Nat.mul_comm q j,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (mul_nonneg hB (hnn _)) _) hboost _

open Filter Topology

/-- No positive argument has a summable weight series. Steps are degree minus one. -/
def ZeroRadius (φ : ℤ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ Summable (fun k : ℕ => φ ((k : ℤ)-1) * r^k)

theorem weight_growth (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (hz : ZeroRadius φ)
    (A : ℝ) (hA : 1 ≤ A) (D : ℕ) :
    ∃ d ≥ D, A^d ≤ φ ((d : ℤ)-1) := by
  by_contra! h
  let r : ℝ := 1/(2*A)
  have DA : 0 < A := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  apply hz r hr
  apply (summable_nat_add_iff D).1
  have H := (summable_nat_add_iff D).2
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  apply H.of_nonneg_of_le
  · intro l
    exact mul_nonneg (hnn _) (pow_nonneg hr.le _)
  · intro l
    have H := h (l+D) (by omega)
    have H' := mul_le_mul_of_nonneg_right H.le (pow_nonneg hr.le (l+D))
    rw [← mul_pow, show A*r = 1/2 by dsimp [r]; field_simp] at H'
    exact H'

theorem existence_boost_degree (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (hz : ZeroRadius φ)
    (j : ℕ) (hj : 0 < j) (B : ℝ) (hB : 0 ≤ B) :
    ∃ d > j, (B * φ ((j : ℤ)-1))^d ≤ φ ((d : ℤ)-1)^j := by
  let A := max 1 (B * φ ((j : ℤ)-1))
  have hA : 1 ≤ A := le_max_left _ _
  obtain ⟨d,hd,hφ⟩ := weight_growth φ hnn hz A hA (j+1)
  have H : 1 ≤ φ ((d : ℤ)-1) := (one_le_pow₀ hA).trans hφ
  refine ⟨d,by omega,?_⟩
  calc
    _ ≤ A^d := pow_le_pow_left₀ (mul_nonneg hB (hnn _)) (le_max_right _ _) _
    _ ≤ φ ((d : ℤ)-1) := hφ
    _ ≤ _ := by
      nth_rw 1 [← pow_one (φ ((d : ℤ)-1))]
      exact pow_le_pow_right₀ H hj

noncomputable def partitionZ (φ : ℤ → ℝ) (n m : ℕ) : ℝ :=
  ∑ w : SizeClass n m, wordWeight φ w.val

theorem single_word_le_partition (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a)
    {n m : ℕ} (w : SizeClass n m) : wordWeight φ w.val ≤ partitionZ φ n m :=
  Finset.single_le_sum (f := fun w : SizeClass n m => wordWeight φ w.val)
    (fun s _ => wordWeight_nonneg φ hnn s.val) (Finset.mem_univ _)

theorem boosted_word_le_partition (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1)
    {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (w : SizeClass n m)
    (j d q : ℕ) (hj : 0 < j) (hjd : j ≤ d)
    (hk : q*d ≤ w.val.count ((j : ℤ)-1))
    (B : ℝ) (hB : 0 ≤ B)
    (hboost : (B * φ ((j : ℤ)-1))^d ≤ φ ((d : ℤ)-1)^j) :
    B^(q*d) * wordWeight φ w.val ≤ partitionZ φ n m := by
  obtain ⟨v,hv,hvs,hva,hvb⟩ :=
    boost_word φ hnn h0 w.val w.property.2.1 j d q hj hjd hk B hB hboost
  rw [w.property.1] at hv
  obtain ⟨u,hu⟩ := word_with_histogram v m hm (by omega)
    (hvs.trans w.property.2.2.1) hva
  let U : SizeClass n m := ⟨u.val,u.property.1.trans hv,u.property.2⟩
  have h := single_word_le_partition φ hnn U
  change wordWeight φ u.val ≤ _ at h
  rw [wordWeight_perm φ hu] at h
  exact hvb.trans h

end KiwiLean.Wave51_2
