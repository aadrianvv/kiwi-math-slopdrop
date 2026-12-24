import KiwiLean.P5d.CellBlocks

/-! Exact deterministic inequalities at two resolutions. Parent indices
come from integer division, including at a shared endpoint. The restriction
uses the entire closed parent interval, not a half-open substitute. -/
namespace KiwiLean.P5d
open Finset
open scoped Classical
noncomputable section

variable {N M d i j : ℕ}

private theorem subcell {u : ↥unitInterval} (hu : u ∈ cell N i) (hM : 0 < M) :
    ∃ j < M, u ∈ cell (N*M) (M*i+j) := by
  let y := (M:ℝ) * ((N:ℝ)*(u:ℝ)-i)
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu.1)
  have hy' : y ≤ M := mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [hu.2])
  let j := min ⌊y⌋₊ (M-1)
  have hj : j < M := (min_le_right _ _).trans_lt (by omega)
  have hj' : (j:ℝ) ≤ y := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hj'' : y ≤ (j:ℝ)+1 := by
    rcases le_total ⌊y⌋₊ (M-1) with h|h
    · rw [show j = ⌊y⌋₊ from min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [show j = M-1 from min_eq_right h,Nat.cast_sub hM,Nat.cast_one,sub_add_cancel]
      exact hy'
  refine ⟨j,hj,?_⟩
  unfold cell
  simp only [Set.mem_ofPred_eq,Nat.cast_mul,Nat.cast_add]
  unfold y at hj' hj''
  constructor <;> linarith only [hj',hj'']

private theorem subindex_lt {M i j a b : ℕ} (h : i < j) (ha : a < M) :
    M*i + a < M*j + b := by
  have hh : M*(i+1) ≤ M*j := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at hh
  omega

theorem count_refine (N : ℕ) (f : WalkPath d) (hM : 0 < M) :
    count N f ≤ count (N*M) f := by
  obtain ⟨s,hs,⟨u,hu,hf⟩,he⟩ := count_attained N f
  have hex (i : ℕ) (hi : i ∈ s) := subcell (hu i hi) hM
  choose! j hj hcell using hex
  let z (i : ℕ) := M*i+j i
  have hz : StrictMonoOn z (↑s : Set ℕ) :=
    fun i hi k _ hik ↦ subindex_lt hik (hj i hi)
  have hin : s.image z ⊆ range (N*M) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_range,mul_comm N]
    exact (subindex_lt (b := 0) (mem_range.mp (hs hi)) (hj i hi)).trans_eq (Nat.add_zero _)
  have hdiv (i : ℕ) (hi : i ∈ s) : z i/M = i := by
    rw [show z i = j i+M*i from Nat.add_comm _ _,Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt (hj i hi),zero_add]
  have hhit : Hits (N*M) f (s.image z) := by
    refine ⟨fun k ↦ u (k/M),?_,?_⟩
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      change u (z i/M) ∈ cell (N*M) (z i)
      rw [hdiv i hi]
      exact hcell i hi
    · intro a ha b hb hab
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
      change f (u (z i/M)) ≤ f (u (z k/M))
      rw [hdiv i hi,hdiv k hk]
      exact hf i hi k hk ((hz.lt_iff_lt hi hk).mp hab)
  rw [← he,← card_image_of_injOn hz.injOn]
  exact le_optimum hin hhit

theorem dyadic_mono (f : WalkPath d) : Monotone (fun k ↦ dyadic k f) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold dyadic
  rw [pow_succ]
  exact count_refine _ _ (by decide)

def blockTime (_hN : 0 < N) (b : Fin N) (t : ↥unitInterval) : ↥unitInterval :=
  ⟨((b.val:ℝ)+(t:ℝ))/N,unitInterval.div_mem
    (add_nonneg (Nat.cast_nonneg b.val) t.property.1) (Nat.cast_nonneg N)
    ((add_le_add le_rfl t.property.2).trans
      (by exact_mod_cast (show b.val+1 ≤ N from b.isLt)))⟩

def zoom (hN : 0 < N) (f : WalkPath d) (b : Fin N) : WalkPath d where
  toFun t := f (blockTime hN b t)
  continuous_toFun := by
    apply f.continuous.comp
    unfold blockTime
    fun_prop

theorem cell_zoom (hN : 0 < N) (hM : 0 < M) (b : Fin N)
    (hj : j < M) {u : ↥unitInterval} (hu : u ∈ cell (N*M) (M*b.val+j)) :
    ∃ t ∈ cell M j, blockTime hN b t = u := by
  have he : (M*b.val+j)/M = b.val := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hM,Nat.div_eq_of_lt hj,zero_add]
  have hp := cell_parent hM hu
  rw [he] at hp
  let t : ↥unitInterval := ⟨(N:ℝ)*(u:ℝ)-b.val,sub_nonneg.mpr hp.1,by linarith only [hp.2]⟩
  refine ⟨t,?_,?_⟩
  · obtain ⟨hl,hh⟩ := hu
    simp only [Nat.cast_add,Nat.cast_mul] at hl hh
    change (j:ℝ) ≤ (M:ℝ)*((N:ℝ)*(u:ℝ)-b.val) ∧
      (M:ℝ)*((N:ℝ)*(u:ℝ)-b.val) ≤ (j:ℝ)+1
    constructor <;> linarith only [hl,hh]
  · apply Subtype.ext
    change ((b.val:ℝ)+((N:ℝ)*(u:ℝ)-b.val))/N = (u:ℝ)
    rw [show (b.val:ℝ)+((N:ℝ)*(u:ℝ)-b.val) = (N:ℝ)*(u:ℝ) by ring,
      mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem local_hits (hN : 0 < N) (hM : 0 < M) (b : Fin N)
    {s : Finset ℕ} {f : WalkPath d} (hh : Hits (N*M) f s) :
    Hits M (zoom hN f b) (locals M s b.val) := by
  obtain ⟨u,hu,hf⟩ := hh
  have hex (j : ℕ) (hj : j ∈ locals M s b.val) :=
    cell_zoom hN hM b (mem_range.mp (locals_subset hM s b.val hj)) (hu _ (local_index hj))
  choose! t ht he using hex
  refine ⟨t,ht,?_⟩
  intro i hi j hj hij
  change f (blockTime hN b (t i)) ≤ f (blockTime hN b (t j))
  rw [he i hi,he j hj]
  exact hf _ (local_index hi) _ (local_index hj) (Nat.add_lt_add_left hij _)

theorem count_split (hN : 0 < N) (hM : 0 < M) (f : WalkPath d) :
    count (N*M) f ≤ count N f * univ.sup (fun b : Fin N ↦ count M (zoom hN f b)) := by
  obtain ⟨s,hs,hh,he⟩ := count_attained (N*M) f
  rw [← he]
  apply card_le_product (fine_parent_count hM hs hh)
  intro b hb
  let i : Fin N := ⟨b,mem_range.mp (parents_subset hM hs hb)⟩
  have hu : (locals M s b).card ≤ count M (zoom hN f i) :=
    le_optimum (locals_subset hM s b) (local_hits hN hM i hh)
  exact hu.trans (Finset.le_sup (f := fun a : Fin N ↦ count M (zoom hN f a)) (mem_univ i))

#print axioms count_refine
#print axioms dyadic_mono
#print axioms count_split
end
end KiwiLean.P5d
