import KiwiLean.S0047.RimGeometry

/-! A provably complete sparse successor catalogue for the character recurrence. Enumerating all
partitions of the lower degree is unnecessary: a removable rim strip is reconstructed by its
top and bottom occupied row. In fact there is at most one possible bottom per top. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

def stripRowsAt (u : List ℕ) (k a b : ℕ) : List ℕ :=
  ((List.range u.length).map fun i =>
    if i < a ∨ b < i then readRow u i else if i < b then readRow u (i+1)-1
    else readRow u a + (b-a) - k).filter (0 < ·)

def rimEndpoint (u : List ℕ) (k a b : ℕ) : Prop :=
  a ≤ b ∧ k + readRow u (b+1) ≤ readRow u a + (b-a) ∧
    readRow u a + (b-a) < k + readRow u b

instance (u : List ℕ) (k a b : ℕ) : Decidable (rimEndpoint u k a b) := by
  unfold rimEndpoint; infer_instance

def potentialRims (u : List ℕ) (k : ℕ) : Finset (List ℕ) :=
  (((range u.length) ×ˢ (range u.length)).filter fun z => rimEndpoint u k z.1 z.2).image
    (fun z => stripRowsAt u k z.1 z.2)

private theorem truncate_zeros_rowLens (ν : YoungDiagram) (L : ℕ) (h : ν.colLen 0 ≤ L) :
    ((List.range L).map ν.rowLen).filter (0 < ·) = ν.rowLens := by
  induction L, h using Nat.le_induction with
  | base =>
    change ν.rowLens.filter _ = ν.rowLens
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using ν.pos_of_mem_rowLens x hx
  | succ L hL ih =>
    rw [List.range_succ, List.map_append, List.filter_append, ih]
    simp [rowLen_eq_zero_of_colLen_le hL]

private theorem stripRowsAt_of_rim {μ ν : YoungDiagram} {a b : ℕ}
    (h : μ.IsRimHook ν) (he : μ.rimHookRows ν = Icc a b) :
    stripRowsAt μ.rowLens (μ.card-ν.card) a b = ν.rowLens := by
  have hab := h.le_of_rimHookRows_eq_Icc he
  have hc := h.card_add_rowLen he
  have hcard := h.card_lt
  have hout (i : ℕ) (hi : i < a ∨ b < i) : ν.rowLen i = μ.rowLen i := by
    apply rowLen_eq_of_notMem_rimHookRows h.le
    rw [he,mem_Icc]; omega
  have hf (i : ℕ) : (if i < a ∨ b < i then readRow μ.rowLens i else
      if i < b then readRow μ.rowLens (i+1)-1 else readRow μ.rowLens a + (b-a) - (μ.card-ν.card)) =
      ν.rowLen i := by
    simp only [readRow_rowLens]
    split_ifs with ho hib
    · exact (hout i ho).symm
    · have hstep := h.rowLen_succ i (rowLen_lt_of_rimHookRows_eq_Icc he (by omega) (by omega))
        (rowLen_lt_of_rimHookRows_eq_Icc he (by omega) (by omega))
      omega
    · have : i = b := by omega
      subst i; omega
  rw [stripRowsAt]
  simp_rw [hf]
  apply truncate_zeros_rowLens
  simpa only [length_rowLens] using colLen_le_of_le h.le 0

/-- No genuine rim-removal successor is missed by the bounded row-interval search. -/
theorem rim_mem_potential {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    ν.rowLens ∈ potentialRims μ.rowLens (μ.card-ν.card) := by
  obtain ⟨a,b,hab,he⟩ := h.exists_rimHookRows_eq_Icc
  have hc := h.card_add_rowLen he
  have hcard := h.card_lt
  have hb : b < μ.rowLens.length := by
    rw [length_rowLens, ← mem_iff_lt_colLen,mem_iff_lt_rowLen]
    have := rowLen_lt_of_rimHookRows_eq_Icc he hab le_rfl
    omega
  have hnext : ν.rowLen (b+1) = μ.rowLen (b+1) := by
    apply rowLen_eq_of_notMem_rimHookRows h.le
    rw [he,mem_Icc]; omega
  have hmono := ν.rowLen_anti b (b+1) (by omega)
  have hlo := rowLen_lt_of_rimHookRows_eq_Icc he hab le_rfl
  refine mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hb⟩,?_⟩,
    stripRowsAt_of_rim h he⟩
  simp only [rimEndpoint,readRow_rowLens]
  omega

/-- The arithmetic endpoint window is so narrow that a fixed starting row has at most one
admissible end. Thus there are at most as many candidates as rows, not as many as partitions. -/
theorem rimEndpoint_unique (μ : YoungDiagram) {k a b c : ℕ}
    (hb : rimEndpoint μ.rowLens k a b) (hc : rimEndpoint μ.rowLens k a c) : b=c := by
  simp only [rimEndpoint,readRow_rowLens] at hb hc
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have := μ.rowLen_anti (b+1) c (by omega); omega
  · have := μ.rowLen_anti (c+1) b (by omega); omega

theorem potentialRims_card_le (μ : YoungDiagram) (k : ℕ) :
    (potentialRims μ.rowLens k).card ≤ μ.rowLens.length := by
  let L := μ.rowLens.length
  let P := (((range L) ×ˢ (range L)).filter fun z => rimEndpoint μ.rowLens k z.1 z.2)
  have hc : P.card ≤ (range L).card := by
    refine card_le_card_of_injOn Prod.fst (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1) ?_
    intro ⟨a,b⟩ hx ⟨a',b'⟩ hy he
    change a = a' at he
    subst a'
    exact Prod.ext rfl (rimEndpoint_unique μ (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  exact Finset.card_image_le.trans (hc.trans (by simp [L]))

#print axioms potentialRims_card_le
#print axioms rim_mem_potential
#print axioms rimEndpoint_unique
end KiwiLean.S0047
