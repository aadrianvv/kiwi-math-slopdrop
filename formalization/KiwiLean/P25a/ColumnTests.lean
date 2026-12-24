import KiwiLean.P25a.TupleIntervals

/-! R407, PATCHES §5. A joint marker/data sequence. Matching a finite
list of its markers to an exterior-indiscernible carrier suffices for
the column comparison. No matching of infinite sequences is required. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {w k : ℕ}

def marker {τ : Type*} (V : τ → Fin (w+1) → α) (t : τ) := V t 0
def data {τ : Type*} (V : τ → Fin (w+1) → α) (t : τ) (j : Fin w) := V t j.succ

def Tagged (G : GroupOn α) {τ : Type*} [LinearOrder τ] (V : τ → Fin (w+1) → α) (k : ℕ) :=
  ∀ i j, Tracks G (marker V) (data V i j) i k

theorem Tagged.move {τ σ : Type*} [LinearOrder τ] [LinearOrder σ]
    {V : τ → Fin (w+1) → α} {W : σ → Fin (w+1) → α}
    (h : Tagged G V k) (e : σ ↪o τ) (g : G) (d : ∀ i j, g.val (V (e i) j) = W i j) :
    Tagged G W k :=
  fun i j => Tracks.transport g (d i j.succ) e (fun t => d t 0) (h (e i) j)

variable {V : ℚ → Fin (w+1) → α}

theorem data_ind {D : Finset α} (h : TI G V D) : TI G (data V) D := by
  intro n p q
  obtain ⟨g,fg,d⟩ := h n p q
  exact ⟨g,fg,fun i j => d i j.succ⟩

theorem Tagged.transport_break (h : Tagged G V k)
    (p q : Fin k ↪o ℚ) (a : ℚ) (lo : ∀ i, p i < a) (hi : ∀ i, a < q i)
    (g : G) (r : ℚ ↪o ℚ)
    (gp : ∀ i, g.val (marker V (p i)) = I (r (p i)))
    (gq : ∀ i, g.val (marker V (q i)) = I (r (q i))) (j : Fin w) :
    ¬ TI G (single (I ∘ r)) {g.val (data V a j)} := by
  intro good
  apply h a j p q lo hi
  intro n u v hu hv
  have move {t : ℚ} (ht : t ∈ Set.range p ∪ Set.range q) :
      g.val.symm (I (r t)) = marker V t := by
    apply g.val.symm_apply_eq.mpr
    rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (gp i).symm
    · exact (gq i).symm
  exact translate_test g⁻¹ (g.val.symm_apply_apply (data V a j))
    (fun i => move (hu i)) (fun i => move (hv i))
    (single_iff.mp good n u v (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _))

theorem tuple_unmove {J : ℚ → Fin w → α} {y : α} (g : G) (gy : g.val y = y)
    (bad : ¬ TI G J {y}) : ¬ TI G (fun i j => g.val (J i j)) {y} := by
  intro h
  exact bad (tuple_move h g⁻¹ (g.val.symm_apply_eq.mpr gy.symm)
    (fun i j => g.val.symm_apply_apply _))

theorem two_bands (E : Finset ℚ) :
    ∃ r s : ℚ ↪o ℚ, (∀ t, r t ∉ E) ∧ (∀ t, s t ∉ E) ∧ ∀ i j, r i < s j := by
  obtain ⟨m,hm⟩ := E.exists_ge
  obtain ⟨a,am⟩ := exists_lt m
  obtain ⟨b,ba⟩ := exists_lt a
  let : Nonempty (Set.Ioo b a) := by
    obtain ⟨z,hz,hz'⟩ := exists_between ba
    exact ⟨⟨z,hz,hz'⟩⟩
  let l := (Order.iso_of_countable_dense ℚ (Set.Iio b)).some
  let u := (Order.iso_of_countable_dense ℚ (Set.Ioo b a)).some
  let r : ℚ ↪o ℚ := l.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let s : ℚ ↪o ℚ := u.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have low (t) : r t < m := lt_trans (l t).property (ba.trans am)
  have high (t) : s t < m := lt_trans (u t).property.2 am
  exact ⟨r,s,fun t ht => (low t).not_ge (hm _ ht),fun t ht => (high t).not_ge (hm _ ht),
    fun i j => lt_trans (l i).property (u j).property.1⟩

#print axioms Tagged.transport_break
end KiwiLean.P25a
