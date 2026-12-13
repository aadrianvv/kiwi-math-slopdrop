import KiwiLean.P5d.HighCut

/-! A pair of successful subwords joined across one independent gap.
The two displacements at the left endpoint and the one at the right
account for the factor three in the jump threshold. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n m u q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}
    {x : ℕ → VectorD d} {R : ℝ}

theorem concat_two (hle : n ≤ q)
    (hs : ∀ i < n, ∀ j < m, StrictStep (walk x i) (walk x (q+j))) :
    strictLis n x + strictLis m (shiftWord q x) ≤ strictLis (q+m) x := by
  obtain ⟨s,hsub,hc,he⟩ := chain_attained StrictStep n (walk x)
  obtain ⟨t,ht,hd,hf⟩ := chain_attained StrictStep m (walk (shiftWord q x))
  let T := t.image (q+·)
  have hlo (i : ℕ) (hi : i ∈ s) := mem_range.mp (hsub hi)
  have hhi (j : ℕ) (hj : j ∈ T) : q ≤ j ∧ j < q+m := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    exact ⟨Nat.le_add_right q _,Nat.add_lt_add_left (mem_range.mp (ht hl)) _⟩
  have hdis : Disjoint s T := disjoint_left.mpr
    (fun i hi hj ↦ (hlo i hi).not_ge (hle.trans (hhi i hj).1))
  have hcT : T.card = t.card := card_image_of_injOn (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
  have hcard : (s ∪ T).card = strictLis n x + strictLis m (shiftWord q x) := by
    exact (card_union_of_disjoint hdis).trans (congrArg₂ Nat.add he (hcT.trans hf))
  have hc' : Chain StrictStep (walk x) (s ∪ T) := by
    intro i hi j hj hij
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact hc _ hi _ hj hij
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact hs _ (hlo _ hi) _ (mem_range.mp (ht hl))
    · exact ((hlo j hj).not_ge (hle.trans ((hhi i hi).1.trans hij.le))).elim
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      intro c
      rw [walk_cut,walk_cut]
      exact add_lt_add_right (hd k hk l hl (Nat.lt_of_add_lt_add_left hij) c) _
  have hs' : s ∪ T ⊆ range (q+m) := by
    intro i hi
    apply mem_range.mpr
    exact (mem_union.mp hi).elim
      (fun hh ↦ (hlo _ hh).trans_le (hle.trans (Nat.le_add_right _ _)))
      (fun hh ↦ (hhi _ hh).2)
  exact hcard.symm.trans_le (le_optimum hs' hc')

def good (n u : ℕ) (R : ℝ) : Set (ℕ → VectorD d) := scores n u ∩ excursionOK n R

def pair (n m u : ℕ) (R : ℝ) : Set (ℕ → VectorD d) :=
  good n u R ∩ shiftWord n ⁻¹' (jump m (3*R) ∩ shiftWord m ⁻¹' good n u R)

theorem shift_twice (n m : ℕ) (x : ℕ → VectorD d) :
    shiftWord m (shiftWord n x) = shiftWord (n+m) x := by
  ext i
  simp only [shiftWord,Nat.add_assoc]

theorem pair_success (hx : x ∈ pair n m u R) : 2*u ≤ strictLis (n+m+n) x := by
  have h₁ : x ∈ good n u R := hx.1
  have h₂ : shiftWord (n+m) x ∈ good n u R := by
    rw [← shift_twice]
    exact hx.2.2
  rw [two_mul]
  refine (Nat.add_le_add (show u ≤ strictLis n x from h₁.1)
    (show u ≤ strictLis n (shiftWord (n+m) x) from h₂.1)).trans
      (concat_two (Nat.le_add_right _ _) ?_)
  intro i hi j hj c
  have hh (z : ℕ → VectorD d) (hz : z ∈ excursionOK n R) (k : ℕ) (hk : k ≤ n) :
      -R ≤ walk z k c ∧ walk z k c ≤ R := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (walk z k) c).trans (hz k hk)
  have hgap : 3*R < walk (shiftWord n x) m c := hx.2.1 c
  rw [walk_cut,walk_cut x n m,Pi.add_apply,Pi.add_apply]
  linarith only [(hh _ h₁.2 i hi.le).2,(hh _ h₁.2 n le_rfl).1,
    (hh _ h₂.2 j hj.le).1,hgap]

variable [IsProbabilityMeasure μ]

theorem good_mass (hp : 1/2 ≤ μ.real (X ⁻¹' scores n u))
    (hr : μ.real (X ⁻¹' (excursionOK n R)ᶜ) ≤ 1/4) :
    1/4 ≤ μ.real (X ⁻¹' good n u R) := by
  have hs : X ⁻¹' scores n u ⊆ (X ⁻¹' good n u R) ∪ (X ⁻¹' (excursionOK n R)ᶜ) := by
    intro ω hw
    by_cases h : X ω ∈ excursionOK n R
    · exact Or.inl ⟨hw,h⟩
    · exact Or.inr h
  have he := hp.trans ((measureReal_mono hs (measure_ne_top μ _)).trans
    (measureReal_union_le _ _))
  linarith only [he,hr]

theorem pair_mass (h : WalkIID X μ)
    (hp : 1/2 ≤ μ.real (X ⁻¹' scores n u))
    (hr : μ.real (X ⁻¹' (excursionOK n R)ᶜ) ≤ 1/4) :
    μ.real (X ⁻¹' jump m (3*R)) / 16 ≤ μ.real (X ⁻¹' scores (n+m+n) (2*u)) := by
  have hl : LocalEvent n (good (d := d) n u R) :=
    (scores_local n u).inter (excursion_local n R)
  have hj := jump_local (d := d) m (3*R)
  have hg := good_mass hp hr
  have hs : X ⁻¹' pair n m u R ⊆ X ⁻¹' scores (n+m+n) (2*u) :=
    fun _ hw ↦ pair_success hw
  refine le_trans ?_ (measureReal_mono hs (measure_ne_top μ _))
  rw [pair,cut h hl (hj.measurable.inter (hl.measurable.preimage (shift_measurable m))),
    cut h hj hl.measurable]
  have ha := mul_le_mul hg
    (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ μ.real (X ⁻¹' jump m (3*R)) from measureReal_nonneg))
    (mul_nonneg measureReal_nonneg (by norm_num)) measureReal_nonneg
  linarith only [ha]

#print axioms pair_mass
end
end KiwiLean.P5d.High
