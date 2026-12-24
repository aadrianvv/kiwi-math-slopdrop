import KiwiLean.P6b.TwoPartPressure
import KiwiLean.P6b.ProbeEndpoint

/-! The selected pair may be internal to one color, or internal to
the exceptional set. Isolates have both colors in their missed set;
ordinary endpoints have just their assigned color. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {A I : Type} {p t C δ ρ σ ξ : ℝ} {H : ℝ → ℝ}

def pairLabel (A : Type) (g : I → Bool) : A ⊕ I → Bool :=
  Sum.elim (fun _ ↦ false) g

def pairMask (A : Type) (g : I → Bool) : A ⊕ I → Finset Bool :=
  Sum.elim (fun _ ↦ univ) (fun i ↦ {g i})

theorem mask_mem (g : I → Bool) (x : A ⊕ I) :
    pairLabel A g x ∈ pairMask A g x := by
  rcases x with a|i
  · exact mem_univ _
  · exact mem_singleton_self _

variable [Fintype I]

theorem pair_tax (A : Type) [Fintype A] (g : I → Bool)
    (hl : 1/2 < p) (hu : p < 1) (t : ℝ) :
    Real.exp (-slope p*t) *
      (((∏ u, ∑ i ∈ pairMask A g u, branchMass 1 p true i) / (((1:ℕ):ℝ)+1)) /
        (∏ u, branchMass 1 p true (pairLabel A g u))) =
      exponential p (Fintype.card A) t / 2 := by
  obtain ⟨hb,hba,hs,_⟩ := pair_profile hl hu
  have ha := hb.trans hba
  have hsum : ∑ i, branchMass 1 p true i = 1 := by rw [Fintype.sum_bool,add_comm]; exact hs
  have hmask : (∏ u, ∑ i ∈ pairMask A g u, branchMass 1 p true i) =
      ∏ i, branchMass 1 p true (g i) := by
    rw [Fintype.prod_sum_type]
    change (∏ _ : A, ∑ i, branchMass 1 p true i) *
      (∏ j, ∑ i ∈ ({g j} : Finset Bool), branchMass 1 p true i) = _
    simp only [hsum,sum_singleton,prod_const_one,one_mul]
  have hlabel : (∏ u, branchMass 1 p true (pairLabel A g u)) =
      (largeMass 1 p)^(Fintype.card A) * (∏ i, branchMass 1 p true (g i)) := by
    rw [Fintype.prod_sum_type]
    change (∏ _ : A, largeMass 1 p) * _ = _
    rw [prod_const,card_univ]
    rfl
  have hpos : 0 < ∏ i, branchMass 1 p true (g i) := by
    apply prod_pos
    intro i _
    cases g i
    · exact ha
    · exact hb
  rw [hmask,hlabel,Nat.cast_one,one_add_one_eq_two,exponential,Real.exp_add,
    mul_comm (-Real.log (largeMass 1 p)),Real.exp_nat_mul,Real.exp_neg,Real.exp_log ha,
    inv_pow,slope]
  field_simp

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

theorem close_pair (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ) :
    ∀ᶠ j in atTop, ∀ (i : Bool) (x y : V j), c j x ≠ i → c j y ≠ i →
      ((crossMiss (G j) (c j) x).card:ℝ) ≤ δ*Fintype.card (V j) →
      ((crossMiss (G j) (c j) y).card:ℝ) ≤ δ*Fintype.card (V j) →
      δ * Fintype.card (V j) ≤ ((pairNeighbors (G j) (c j) x y i).card:ℝ) := by
  have hs : ∀ᶠ j in atTop, ∀ i, smallMass 1 p / 2 < partMass (c j) i :=
    eventually_all.mpr fun i ↦ (h.hm i).eventually_const_lt (P.lb i)
  filter_upwards [hs,h.hn.eventually (eventually_gt_atTop 0)] with j hm hn
  intro i x y hx hy hd he
  have hh : ((colorPart (c j) i).card:ℝ) ≤ ((pairNeighbors (G j) (c j) x y i).card:ℝ) +
      ((crossMiss (G j) (c j) x).card:ℝ) + ((crossMiss (G j) (c j) y).card:ℝ) := by
    exact_mod_cast pair_neighbors_lower (G j) (c j) x y i hx hy
  have hmass : smallMass 1 p / 2 < ((colorPart (c j) i).card:ℝ)/Fintype.card (V j) := hm i
  linarith only [hh,hd,he,(lt_div_iff₀ hn).mp hmass,mul_le_mul_of_nonneg_right P.small hn.le]

#print axioms pair_tax
#print axioms close_pair
end
end KiwiLean.P6b.TwoPart
