module

public import KiwiLean.P6a.DegreeEntropyBasic
public import KiwiLean.P6a.Mismatch

/-! Part proportions, degree statistics and edit costs under merging. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V]

/-- Proportion of vertices assigned the label i. -/
def partMass (c : V → I) (i : I) : ℝ :=
  (#{x | c x = i} : ℝ) / Fintype.card V

lemma partMass_nonneg (c : V → I) (i : I) : 0 ≤ partMass c i := by
  unfold partMass
  positivity

private lemma sum_div {α : Type} [Fintype α] (f : α → ℝ) (r : ℝ) :
    (∑ i, f i) / r = ∑ i, f i / r := by
  simp only [div_eq_mul_inv, sum_mul]

variable [Fintype I]

lemma partMass_sum_mul (c : V → I) (f : I → ℝ) :
    ∑ i, partMass c i * f i = (∑ x, f (c x)) / Fintype.card V := by
  simp only [partMass,div_mul_eq_mul_div,← sum_div,← sum_boole,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

lemma partMass_comp [DecidableEq J] (c : V → I) (b : I → J) (j : J) :
    partMass (b ∘ c) j = ∑ i ∈ univ.filter (fun i => b i = j), partMass c i := by
  simpa only [partMass,Function.comp_apply,mul_ite,mul_one,mul_zero,← sum_filter,
    sum_const,nsmul_eq_mul] using
    (partMass_sum_mul c (fun i => if b i = j then 1 else 0)).symm

variable [Nonempty V]

lemma partMass_sum (c : V → I) : ∑ i, partMass c i = 1 := by
  simpa only [mul_one,sum_const,nsmul_eq_mul,card_univ,div_self (by positivity :
    (Fintype.card V : ℝ) ≠ 0)] using partMass_sum_mul c (fun _ => 1)

omit [Nonempty V] in
private lemma collision (c : V → I) :
    ∑ i, partMass c i ^ 2 = (∑ x, partMass c (c x)) / Fintype.card V := by
  simpa only [sq] using partMass_sum_mul c (partMass c)

private def same (c : V → I) : Finset (V × V) :=
  univ.filter fun p => c p.2 = c p.1

private lemma same_card (c : V → I) :
    ((same c).card : ℝ) = (∑ i, partMass c i ^ 2) * (Fintype.card V : ℝ)^2 := by
  rw [collision]
  simp only [same,partMass,← sum_boole,Fintype.sum_prod_type,← sum_div]
  field_simp

variable {G : SimpleGraph V} {ε : ℝ}

theorem mismatch_merge [Fintype J] (c : V → I) (b : I → J)
    (h : (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2) :
    (mismatch G.Adj (fun x y => b (c x) ≠ b (c y)) : ℝ) ≤
      (ε + ((∑ j, partMass (b ∘ c) j ^ 2) - ∑ i, partMass c i ^ 2)) *
        (Fintype.card V : ℝ)^2 := by
  have hs : same c ⊆ same (b ∘ c) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,congrArg b (mem_filter.mp hp).2⟩
  have hd : differences G.Adj (fun x y => b (c x) ≠ b (c y)) ⊆
      differences G.Adj (fun x y => c x ≠ c y) ∪ (same (b ∘ c) \ same c) := by
    rintro ⟨x,y⟩ hp
    apply mem_union.mpr
    by_cases hxy : G.Adj x y ↔ c x ≠ c y
    · right
      have hh := mem_differences.mp hp
      have hne : c x ≠ c y := fun he => hh ⟨fun h => (hxy.mp h he).elim,
        fun h => (h (congrArg b he)).elim⟩
      have he : b (c x) = b (c y) := by
        by_contra h'
        exact hh ⟨fun _ => h',fun _ => hxy.mpr hne⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he.symm⟩,
        fun hm => hne (mem_filter.mp hm).2.symm⟩
    · exact .inl (mem_differences.mpr hxy)
  have hc : ((same (b ∘ c) \ same c).card : ℝ) + (same c).card = (same (b ∘ c)).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  rw [same_card,same_card] at hc
  refine (Nat.cast_le.mpr ((card_le_card hd).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  unfold mismatch at h
  linarith only [h,hc]

variable [DecidableRel G.Adj]

omit [Fintype I] in
lemma partMass_degree (c : V → I)
    (h : (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2) :
    ∑ x, |partMass c (c x) - nonadjFrac G x| ≤ ε * Fintype.card V := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have ht : ∑ x, ∑ y, |(if c y = c x then (1:ℝ) else 0) - TightLaw.absent G x y| =
      (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) := by
    simp only [mismatch,differences,← sum_boole,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h₁ : G.Adj x y <;> by_cases h₂ : c y = c x <;>
      simp [TightLaw.absent,h₁,h₂,Ne.symm]
  simp only [partMass,nonadjFrac,← sum_boole,← sub_div,abs_div,abs_of_pos hn,← sum_div,
    ← sum_sub_distrib]
  rw [div_le_iff₀ hn,mul_assoc,← sq]
  exact (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans (ht.le.trans h)

omit [Fintype I] [Nonempty V] in
private lemma density_mean :
    density G = (∑ x, nonadjFrac G x) / Fintype.card V := by
  simp only [density,nonadjFrac,TightLaw.absent,← sum_boole,Fintype.sum_prod_type,← sum_mul,
    sq,div_eq_mul_inv,mul_inv,mul_assoc]

theorem partMass_density (c : V → I)
    (h : (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2) :
    |(∑ i, partMass c i ^ 2) - density G| ≤ ε := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  rw [collision,density_mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  exact (abs_sum_le_sum_abs _ _).trans (partMass_degree c h)

private lemma log_gap {x y τ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < τ) :
    log (x+τ) - log (y+τ) ≤ |y-x|/τ := by
  have hp : 0 < y+τ := by positivity
  rw [← log_div (by positivity) hp.ne']
  calc
    _ ≤ (x+τ)/(y+τ) - 1 := log_le_sub_one_of_pos (by positivity)
    _ = (x-y)/(y+τ) := by field_simp; ring
    _ ≤ |y-x|/(y+τ) := div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hp.le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) ht (by linarith)

theorem partMass_entropy (c : V → I)
    (h : (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2)
    {τ : ℝ} (ht : 0 < τ) :
    -(∑ i, partMass c i * log (partMass c i + τ)) ≤ degreeEntropy τ G + ε/τ := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hs := sum_le_sum (s := univ) (fun x _ => log_gap (nonadjFrac_nonneg G x)
    (partMass_nonneg c (c x)) ht)
  rw [sum_sub_distrib,← sum_div] at hs
  have he := hs.trans (div_le_div_of_nonneg_right (partMass_degree c h) ht.le)
  rw [partMass_sum_mul c (fun i => log (partMass c i + τ)),degreeEntropy,← neg_div,
    div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',div_mul_eq_mul_div]
  linarith only [he]

end
end KiwiLean.P6a
