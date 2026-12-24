import KiwiLean.R199.LevelSigns

/-!
# The one-step gain and the forbidden mass interval

If a fibre has squared label one, single hits are impossible.
Both projected signs keep every original point avoiding the
exceptional primes, and together they cover all single hits.
Using the single-hit bound twice costs at most 3π(N)/2 instead
of π(N)/2; this harmless loss avoids a separate pair estimate.
-/

namespace KiwiLean.R199

open Finset
open scoped Classical
noncomputable section

def Sign.fibre (h : Sign) (N : ℕ) (b : ℝ) :=
  (segment N).filter fun n => h.value n = b

namespace Phase

def load (g : Phase) (N j : ℕ) := mass (g.level N j)

private theorem paired {F U S H K : Finset ℕ}
    (sub : S ⊆ U) (apart : Disjoint F S)
    (keep : F \ U ⊆ H ∩ K) (cover : S ⊆ H ∪ K) :
    2*(F.card:ℝ) + 3*S.card - 2*U.card ≤ H.card + (K.card:ℝ) := by
  have large : F ∪ S ⊆ (F \ U) ∪ U := by
    intro n hn
    by_cases h : n ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp hn).resolve_right (fun hs => h (sub hs)), h⟩)
  have both : (F \ U) ∪ S ⊆ H ∪ K :=
    union_subset ((keep.trans inter_subset_left).trans subset_union_left) cover
  have disj : Disjoint (F \ U) S := apart.mono_left sdiff_subset
  have lo := (card_le_card large).trans (card_union_le _ _)
  have hi := card_le_card both
  rw [card_union_of_disjoint apart] at lo
  rw [card_union_of_disjoint disj] at hi
  have size : 2*F.card + 3*S.card ≤ H.card + K.card + 2*U.card := by
    have := card_union_add_card_inter H K
    have := card_le_card keep
    omega
  rw [sub_le_iff_le_add]
  exact_mod_cast size

private theorem covers_signs {g : Phase} {N j : ℕ} {h k : Sign}
    {b : ℝ} (unit : b = 1 ∨ b = -1)
    (opp : ∀ n ∈ singleHit (g.level N (j+1)) N, k.value n = -h.value n) :
    singleHit (g.level N (j+1)) N ⊆ h.fibre N b ∪ k.fibre N b := by
  intro n hn
  have mem := (mem_hit.mp (singleHit_subset _ _ hn)).1
  have he : h.value n = b ∨ k.value n = b := by
    rw [opp _ hn]
    rcases h.unit n with hs|hs <;> rcases unit with hb|hb <;> simp [hs, hb]
  exact mem_union.mpr (he.imp (fun e => mem_filter.mpr ⟨mem,e⟩) (fun e => mem_filter.mpr ⟨mem,e⟩))

theorem gain {g : Phase} {N j : ℕ} {b : ℝ} (unit : b = 1 ∨ b = -1)
    {F : Finset ℕ} (seg : F ⊆ segment N)
    (fibre : ∀ n ∈ F, g.value n ^ (2^j : ℕ) = (b:ℂ)) :
    ∃ h : Sign, g.Represents N j h ∧
      (F.card:ℝ) + N * g.load N (j+1) * (1 - 3*g.load N (j+1))/2 -
        3*((Nat.primesLE N).card : ℝ)/2 ≤ (h.fibre N b).card := by
  let B := g.level N (j+1)
  have apart : Disjoint F (singleHit B N) := by
    apply disjoint_left.mpr
    intro n hn hit
    apply single_nontrivial hit
    rw [pow_succ, pow_mul, fibre n hn]
    rcases unit with h|h <;> norm_num [h]
  obtain ⟨h, k, hs, ks, opp⟩ := g.signs N j
  have keeps (a : Sign) (ha : g.Represents N j a) : F \ hit B N ⊆ a.fibre N b := by
    intro n hn
    obtain ⟨mem, clean⟩ := mem_sdiff.mp hn
    exact mem_filter.mpr ⟨seg mem, Complex.ofReal_injective
      ((ha.2 n (seg mem) clean).trans (fibre _ mem))⟩
  have both := paired (singleHit_subset B N) apart
    (subset_inter (keeps _ hs) (keeps _ ks)) (covers_signs unit opp)
  have lo := singleHit_lower (g.level_sub N (j+1))
  have hi := hit_bound B N
  unfold load
  rcases le_total (h.fibre N b).card (k.fibre N b).card with le|le
  · exact ⟨k, ks, by linarith [Nat.cast_le (α := ℝ) |>.mpr le]⟩
  · exact ⟨h, hs, by linarith [Nat.cast_le (α := ℝ) |>.mpr le]⟩

theorem single_disjoint (g : Phase) (N j : ℕ) :
    Disjoint (g.target N) (singleHit (g.level N (j+1)) N) := by
  apply disjoint_left.mpr
  intro n hn one
  apply single_nontrivial one
  rw [(mem_filter.mp hn).2, pow_succ', pow_mul]
  norm_num

/-- A uniform gap at density 82%. All levels refer to the unchanged
phase and the bound is independent of the number of such levels. -/
theorem quarter {g : Phase} {N j : ℕ} (pos : 0 < N)
    (few : ((Nat.primesLE N).card:ℝ) ≤ (1/200)*N)
    (large : 82/100*(N:ℝ) ≤ (g.target N).card)
    (small : g.load N (j+1) < 2/3) : g.load N (j+1) < 1/4 := by
  by_contra! lower
  have hi : g.load N (j+1) ≤ 3/4 := by linarith
  have bound : 3/16 ≤ g.load N (j+1) - (g.load N (j+1))^2 := by
    nlinarith
  have sub : g.target N ∪ singleHit (g.level N (j+1)) N ⊆ segment N := by
    apply union_subset (filter_subset _ _)
    intro n hn
    exact (mem_hit.mp (singleHit_subset _ _ hn)).1
  have size := card_le_card sub
  rw [card_union_of_disjoint (single_disjoint _ _ _), card_segment] at size
  have real := Nat.cast_le (α := ℝ) |>.mpr size
  rw [Nat.cast_add] at real
  have nn : (0:ℝ) < N := by exact_mod_cast pos
  unfold load at bound
  linarith [mul_le_mul_of_nonneg_left bound nn.le, singleHit_lower (g.level_sub N (j+1))]

end Phase
end
end KiwiLean.R199
