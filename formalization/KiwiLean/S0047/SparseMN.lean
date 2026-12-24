import KiwiLean.S0047.SparseRims

/-! A sparse exact Murnaghan--Nakayama evaluator and a certificate soundness theorem.
Only rim-removal successors of a queried state need to occur in an untrusted cache. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

private instance decValid (v : List ℕ) (m : ℕ) : Decidable (validRows v m m) := by
  unfold validRows; infer_instance

def sparseLower (u : List ℕ) (m : ℕ) : Finset (List ℕ) :=
  (potentialRims u (u.sum-m)).filter fun v => validRows v m m ∧ rowRimTest u v

private theorem realizeRows {v : List ℕ} {m : ℕ} (h : validRows v m m) :
    ∃ ν : YoungDiagram, ν.rowLens = v ∧ ν.card = m := by
  let ν := ofRowLens v h.2.1
  have he : ν.rowLens = v := rowLens_ofRowLens_eq_self (fun x hx => (h.2.2 x hx).1)
  exact ⟨ν,he, by rw [←sum_rowLens_eq_card, he, h.1]⟩

theorem sparseLower_eq (u : List ℕ) {n : ℕ} (hu : validRows u n n) (m : ℕ) :
    sparseLower u m = (partitionRows m m).toFinset.filter fun v => rowRimTest u v := by
  ext v
  simp only [sparseLower,mem_filter,List.mem_toFinset,mem_partitionRows]
  constructor
  · intro h; exact h.2
  · rintro ⟨hv,hr⟩
    refine ⟨?_,hv,hr⟩
    obtain ⟨μ,rfl,rfl⟩ := realizeRows hu
    obtain ⟨ν,rfl,rfl⟩ := realizeRows hv
    rw [sum_rowLens_eq_card]
    exact rim_mem_potential ((rowRimTest_rowLens _ _).mp hr)

theorem sparseLower_card_le (u : List ℕ) {n : ℕ} (hu : validRows u n n) (m : ℕ) :
    (sparseLower u m).card ≤ u.length := by
  obtain ⟨μ,rfl,rfl⟩ := realizeRows hu
  exact (card_filter_le _ _).trans (potentialRims_card_le μ _)

/-- Removing one (largest, for sorted cycle lists) cycle only visits actual rim candidates. -/
theorem mnRows_eq_sparse (u : List ℕ) (a : ℕ) (c : List ℕ) (hu : validRows u (a+c.sum) (a+c.sum)) :
    mnRows u (a::c) = ∑ v ∈ sparseLower u c.sum, rowRimWeight u v * mnRows v c := by
  rw [mnRows, ←List.sum_toFinset _ (partitionRows_nodup _ _), sparseLower_eq _ hu, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : rowRimTest u v <;> simp [hv, rowRimWeight]

/-- Partial candidate store, indexed by (shape, suffix of cycle lengths). An absent entry is
allowed. A claimed entry may not silently treat an uncited child as zero. -/
abbrev MNCache := List ℕ → List ℕ → Option ℤ

def mnCacheNode (F : MNCache) (u c : List ℕ) : Bool :=
  match F u c with
  | none => true
  | some z =>
    match c with
    | [] => z == (if u=[] then 1 else 0)
    | _::xs =>
      let S := sparseLower u xs.sum
      decide (∀ v ∈ S, (F v xs).isSome = true) &&
        (z == ∑ v ∈ S, rowRimWeight u v * (F v xs).getD 0)

/-- Every returned number is correct, even if the table covers only the queried states and their
rim-removal descendants. This imposes no assumptions on absent entries. -/
theorem mnCache_sound (F : MNCache)
    (ok : ∀ u c z, F u c = some z → validRows u c.sum c.sum → mnCacheNode F u c = true)
    (u c : List ℕ) {z : ℤ} (hz : F u c = some z) (hu : validRows u c.sum c.sum) :
    z = mnRows u c := by
  induction c generalizing u z with
  | nil => simpa [mnCacheNode,hz,mnRows] using ok u [] z hz hu
  | cons a xs ih =>
    have h := ok u (a::xs) z hz hu
    simp only [mnCacheNode,hz,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rw [h.2, mnRows_eq_sparse _ _ _ (by simpa only [List.sum_cons] using hu)]
    apply sum_congr rfl
    intro v hv
    have hc := h.1 v hv
    have hy : validRows v xs.sum xs.sum := (mem_filter.mp hv).2.1
    cases he : F v xs with
    | none => simp [he] at hc
    | some y => simp only [Option.getD_some]; rw [ih _ he hy]

#print axioms sparseLower_card_le
#print axioms mnCache_sound
end KiwiLean.S0047
