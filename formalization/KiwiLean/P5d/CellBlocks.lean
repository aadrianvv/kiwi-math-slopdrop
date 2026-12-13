import KiwiLean.P5d.CellCount

/-! Block decomposition of index sets, with a unique parent assigned
by the fine index. Boundary witnesses can be shared, but a fine cell is
never reassigned according to which endpoint its witness happens to use. -/
namespace KiwiLean.P5d
open Finset
open scoped Classical
noncomputable section

def parents (M : ℕ) (s : Finset ℕ) := s.image (fun i ↦ i/M)

def locals (M : ℕ) (s : Finset ℕ) (b : ℕ) :=
  (s.filter (fun i ↦ i/M = b)).image (fun i ↦ i%M)

variable {N M d i j b : ℕ} {s : Finset ℕ}

theorem mem_parents : b ∈ parents M s ↔ ∃ i ∈ s, i/M = b := mem_image

theorem mem_locals : j ∈ locals M s b ↔ ∃ i ∈ s, i/M = b ∧ i%M = j := by
  simp only [locals,mem_image,mem_filter,and_assoc]

theorem local_index (hj : j ∈ locals M s b) : M*b+j ∈ s := by
  obtain ⟨i,hi,rfl,rfl⟩ := mem_locals.mp hj
  rwa [Nat.div_add_mod]

theorem parents_subset (hM : 0 < M) (hs : s ⊆ range (N*M)) : parents M s ⊆ range N := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_parents.mp hb
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (mem_range.mp (hs hi)))

theorem locals_subset (hM : 0 < M) (s : Finset ℕ) (b : ℕ) : locals M s b ⊆ range M := by
  intro j hj
  obtain ⟨i,_,_,rfl⟩ := mem_locals.mp hj
  exact mem_range.mpr (Nat.mod_lt i hM)

theorem card_locals (M : ℕ) (s : Finset ℕ) (b : ℕ) :
    (locals M s b).card = (s.filter (fun i ↦ i/M = b)).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  have hh : i%M = j%M := he
  calc
    i = M*(i/M)+i%M := (Nat.div_add_mod i M).symm
    _ = M*(j/M)+j%M := by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,hh]
    _ = j := Nat.div_add_mod j M

theorem card_split (M : ℕ) (s : Finset ℕ) :
    (∑ b ∈ parents M s, (locals M s b).card) = s.card := by
  simp_rw [card_locals]
  rw [sum_card_fiberwise_eq_card_filter s (parents M s) (fun i ↦ i/M)]
  exact congrArg Finset.card (filter_true_of_mem (fun i hi ↦ mem_parents.mpr ⟨i,hi,rfl⟩))

theorem card_le_product {A B : ℕ} (h : (parents M s).card ≤ A)
    (hl : ∀ b ∈ parents M s, (locals M s b).card ≤ B) : s.card ≤ A*B := by
  calc
    _ = ∑ b ∈ parents M s, (locals M s b).card := (card_split M s).symm
    _ ≤ ∑ _b ∈ parents M s, B := sum_le_sum hl
    _ = (parents M s).card * B := by rw [sum_const,smul_eq_mul]
    _ ≤ A*B := Nat.mul_le_mul_right _ h

theorem cell_parent (hM : 0 < M) {u : ↥unitInterval} (hu : u ∈ cell (N*M) i) :
    u ∈ cell N (i/M) := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hlo : (↑(i/M) : ℝ) * M ≤ i := by exact_mod_cast Nat.div_mul_le_self i M
  have hhi : (i:ℝ)+1 ≤ (↑(i/M)+1 : ℝ)*M := by
    exact_mod_cast (show i+1 ≤ (i/M+1)*M from
      (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _))
  obtain ⟨h₁,h₂⟩ := hu
  rw [Nat.cast_mul] at h₁ h₂
  constructor
  · apply le_of_mul_le_mul_right _ hm
    linarith only [hlo,h₁]
  · apply le_of_mul_le_mul_right _ hm
    linarith only [hhi,h₂]

/-- Choose one representative in each occupied parent, retaining
the single simultaneous order witness. -/
theorem parent_hits {f : WalkPath d} (u : ℕ → ↥unitInterval)
    (hu : ∀ i ∈ s, u i ∈ cell N (i/M))
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → f (u i) ≤ f (u j)) :
    Hits N f (parents M s) := by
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

theorem fine_parent_count (hM : 0 < M) {f : WalkPath d}
    (hs : s ⊆ range (N*M)) (hh : Hits (N*M) f s) :
    (parents M s).card ≤ count N f := by
  obtain ⟨u,hu,hf⟩ := hh
  exact le_optimum (parents_subset hM hs) (parent_hits u (fun i hi ↦ cell_parent hM (hu i hi)) hf)

#print axioms card_le_product
#print axioms fine_parent_count
end
end KiwiLean.P5d
