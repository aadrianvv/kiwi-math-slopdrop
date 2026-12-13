import KiwiLean.P5e.ConePieceScore

/-! A parent retains one simultaneous witness; every selected child
in a parent is controlled by one translated and rescaled path word. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Finset KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {N M d : ℕ} {K : Set (VectorD d)} {f : WalkPath d}
    {s : Finset ℕ} {x : ℕ → VectorD d} {a : ℝ}

theorem parent_witness {f : WalkPath d} (u : ℕ → ↥unitInterval)
    (hu : ∀ i ∈ s, u i ∈ cell N (i/M))
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → Step K (f (u i)) (f (u j))) :
    hits K N f (parents M s) := by
  have hex (b : ℕ) (hb : b ∈ parents M s) := mem_parents.mp hb
  choose! z hz hq using hex
  refine ⟨fun b ↦ u (z b),?_,?_⟩
  · intro b hb
    simpa only [hq b hb] using hu _ (hz b hb)
  · intro b hb c hc hbc
    apply hf _ (hz b hb) _ (hz c hc)
    by_contra! hle
    have hh : z c / M ≤ z b / M := Nat.div_le_div_right hle
    rw [hq c hc,hq b hb] at hh
    exact hbc.not_ge hh

theorem local_witness (hN : 0 < N) (hM : 0 < M) (b : Fin N)
    (hh : hits K (N*M) f s) :
    hits K M (zoom hN f b) (locals M s b.val) := by
  obtain ⟨u,hu,hf⟩ := hh
  have hex (j : ℕ) (hj : j ∈ locals M s b.val) :=
    cell_zoom hN hM b (mem_range.mp (locals_subset hM s b.val hj)) (hu _ (local_index hj))
  choose! t ht he using hex
  refine ⟨t,ht,?_⟩
  intro i hi j hj hij
  change Step K (f (blockTime hN b (t i))) (f (blockTime hN b (t j)))
  rw [he i hi,he j hj]
  exact hf _ (local_index hi) _ (local_index hj) (Nat.add_lt_add_left hij _)

theorem cell_product (hk : Pointed K) (hN : 0 < N) (hM : 0 < M) (f : WalkPath d) :
    cells K (N*M) f ≤ cells K N f * univ.sup (fun b : Fin N ↦ cells K M (segment hN b f)) := by
  obtain ⟨s,hs,hh,he⟩ := cells_attained K (N*M) f
  rw [← he]
  have hp : (parents M s).card ≤ cells K N f := by
    obtain ⟨u,hu,hf⟩ := hh
    exact le_optimum (parents_subset hM hs)
      (parent_witness u (fun i hi ↦ cell_parent hM (hu i hi)) hf)
  apply card_le_product hp
  intro b hb
  let i : Fin N := ⟨b,mem_range.mp (parents_subset hM hs hb)⟩
  have hu : (locals M s b).card ≤ cells K M (segment hN i f) := by
    obtain ⟨u,hu,hf⟩ := local_witness hN hM i hh
    exact le_optimum (locals_subset hM s b) (show hits K M (segment hN i f) (locals M s b) from
      ⟨u,hu,fun j hj k hk' hjk ↦ (compare_piece hk hN _ _ (zoom hN f i 0)).mpr
        (hf j hj k hk' hjk)⟩)
  exact hu.trans (Finset.le_sup (f := fun b : Fin N ↦ cells K M (segment hN b f)) (mem_univ i))

theorem sample_parents (hk : Pointed K) (hM : 0 < M) (ha : 0 ≤ a)
    (hs : s ⊆ range (N*M)) (hc : Chain (Step K) x s)
    (hf : Samples (N*M) x f a) : (parents M s).card ≤ cells K N f := by
  have hex (i : ℕ) (hi : i ∈ s) := hf i (mem_range.mp (hs hi))
  choose! u hu he using hex
  apply le_optimum (parents_subset hM hs)
  apply parent_witness u
  · intro i hi
    apply cell_parent hM
    unfold cell
    simp only [Set.mem_ofPred_eq,hu i hi]
    exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩
  · intro i hi j hj hij
    rw [he i hi,he j hj]
    unfold Step
    rw [← smul_sub]
    exact hk.smul a ha _ (hc i hi j hj hij)

theorem sample_product (hk : Pointed K) (hM : 0 < M) (ha : 0 ≤ a)
    (hf : Samples (N*M) x f a) :
    chainLength (Step K) (N*M) x ≤ cells K N f * blockMax (Step K) N M x := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained (Step K) (N*M) x
  rw [← he]
  apply card_le_product (sample_parents hk hM ha hs hc hf)
  intro b hb
  have h₁ : (locals M s b).card ≤ chainLength (Step K) M (block x M b) :=
    le_optimum (locals_subset hM s b) (chain_local hc M b)
  exact h₁.trans (Finset.le_sup (f := fun b ↦ chainLength (Step K) M (block x M b))
    (parents_subset hM hs hb))

theorem sample_dyadic (hk : Pointed K) (k m : ℕ) (ha : 0 ≤ a)
    (hf : Samples (2^(k+m)) (walk x) f a) :
    lis K (2^(k+m)) x ≤ cells K (2^k) f * blockMax (Step K) (2^k) (2^m) (walk x) := by
  rw [pow_add] at hf ⊢
  exact sample_product hk (by positivity) ha hf

theorem block_sup (K : Set (VectorD d)) (N M : ℕ) (x : ℕ → VectorD d) :
    blockMax (Step K) N M (walk x) ≤
      univ.sup (fun c : Fin N ↦ lis K M (shiftWord (M*c.val) x)) := by
  apply Finset.sup_le_iff.mpr
  intro b hb
  let c : Fin N := ⟨b,mem_range.mp hb⟩
  apply le_trans _ (Finset.le_sup (f := fun c : Fin N ↦ lis K M (shiftWord (M*c.val) x))
    (mem_univ c))
  obtain ⟨s,hs,hh,he⟩ := chain_attained (Step K) M (block (walk x) M b)
  rw [← he]
  apply le_optimum (P := Chain (Step K) (walk (shiftWord (M*b) x))) hs
  intro i hi j hj hij
  have ht := hh i hi j hj hij
  change walk x (M*b+j) - walk x (M*b+i) ∈ K at ht
  rw [walk_add,walk_add,add_sub_add_left_eq_sub] at ht
  exact ht

#print axioms cell_product
#print axioms sample_dyadic
#print axioms block_sup
end
end KiwiLean.P5e.KOrder