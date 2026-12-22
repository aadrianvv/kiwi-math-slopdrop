import KiwiLean.S0001.CutHeatPairBlock

/-! All finite data and existence facts for the signed irreducible generator
endpoint, including exact expected hitting/meeting time as normalized survival
series. The last analytic estimates are separated as the two inputs to the
assembly lemma; other modules discharge them. -/

open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Matrix NormedSpace Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

structure AldousSetup (Q : V → V → ℝ) where
  w : V → ℝ
  h : V → V → ℝ
  hs : V → V → ℝ
  m : V × V → ℝ
  H : ℝ
  r : ℝ
  generator : IsGenerator Q
  n_large : 1 < Fintype.card V
  w_pos : ∀ x, 0 < w x
  w_sum : ∑ x, w x = 1
  stationary : IsStationary w Q
  h_dir : ∀ y, rateDirichlet (jumpRates Q) (h (y)) y
  hs_dir : ∀ y, rateDirichlet (revRate w (jumpRates Q)) (hs y) y
  H_pos : 0 < H
  H_attained : ∃ x y, H = h y x
  H_upper : ∀ y x, h y x ≤ H
  Hs_upper : ∀ y x, hs y x ≤ 2 * H * ((Fintype.card V : ℝ) - 1)
  m_dir : pairDirichlet w (jumpFlow w (jumpRates Q)) m
  r_pos : 0 < r
  r_cap : ∀ x, ∑ z, jumpFlow w (jumpRates Q) x z ≤ r * w x
  r_pair_cap : ∀ x, ∑ z, pairFlow w (jumpFlow w (jumpRates Q)) x z ≤ r * pairMass w x

namespace AldousSetup

variable {Q : V → V → ℝ}

def a (S : AldousSetup Q) : V → V → ℝ := jumpFlow S.w (jumpRates Q)

def c (S : AldousSetup Q) : V → V → ℝ := symmetricPart S.a

def B (S : AldousSetup Q) : ℝ := 2 * S.H * ((Fintype.card V : ℝ) - 1)

lemma B_pos (S : AldousSetup Q) : 0 < S.B := by
  unfold B
  have hn : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast S.n_large
  exact mul_pos (mul_pos (by norm_num) S.H_pos) (sub_pos.mpr hn)

lemma a_nonneg (S : AldousSetup Q) : ∀ x z, 0 ≤ S.a x z :=
  fun x z ↦ mul_nonneg (S.w_pos x).le (jumpRates_nonneg Q S.generator x z)

lemma a_balanced (S : AldousSetup Q) : balanced S.a :=
  jumpFlow_balanced S.w (jumpRates Q) (jumpRates_stationary Q S.w S.generator S.stationary)

lemma c_nonneg (S : AldousSetup Q) : ∀ x z, 0 ≤ S.c x z := by
  intro x z
  exact div_nonneg (add_nonneg (S.a_nonneg x z) (S.a_nonneg z x)) (by norm_num)

lemma c_symm (S : AldousSetup Q) : ∀ x z, S.c x z = S.c z x := by
  intro x z
  unfold c symmetricPart
  ring

lemma h_weighted_dir (S : AldousSetup Q) : ∀ y, dirichlet S.a S.w (S.h y) y :=
  fun y ↦ jumpFlow_dirichlet S.w (jumpRates Q) (S.h y) y (S.h_dir y)

lemma hs_weighted_dir (S : AldousSetup Q) : ∀ y, dirichlet S.c S.w (S.hs y) y := by
  intro y
  unfold c a
  rw [← revRate_flow S.w (jumpRates Q) S.w_pos]
  exact jumpFlow_dirichlet S.w (revRate S.w (jumpRates Q)) (S.hs y) y (S.hs_dir y)

lemma h_nonneg (S : AldousSetup Q) : ∀ y x, 0 ≤ S.h y x :=
  fun y ↦ dirichlet_nonnegative S.a S.w (S.h y) y S.w_pos S.a_nonneg (S.h_weighted_dir y)

lemma hs_nonneg (S : AldousSetup Q) : ∀ y x, 0 ≤ S.hs y x :=
  fun y ↦ dirichlet_nonnegative S.c S.w (S.hs y) y S.w_pos S.c_nonneg (S.hs_weighted_dir y)

lemma h_s_bound (S : AldousSetup Q) : ∀ y x, S.hs y x ≤ S.B := S.Hs_upper

lemma actual_hitting_series (S : AldousSetup Q) (y x : V) :
    HasSum (fun n ↦ HittingSeries.evolve
      (HittingSeries.step (Uniformization.transition S.a S.w S.r) y)
      n (HittingSeries.alive y) x / S.r) (S.h y x) :=
  Uniformization.uniformization_hitting_series S.a S.w (S.h y) S.r y S.a_nonneg S.w_pos S.r_pos
    S.r_cap (S.h_nonneg y) (S.h_weighted_dir y).1 (S.h_weighted_dir y).2 x

lemma actual_meeting_series (S : AldousSetup Q) (x : V × V) :
    HasSum (fun n ↦ HittingSeries.evolve
      (SetSeries.step (pairUniform S.w S.a S.r) PairHitting.diagonal)
      n (SetSeries.alive PairHitting.diagonal) x / S.r) (S.m x) :=
  pair_uniformized_series S.w S.a S.m S.w_pos S.a_nonneg S.m_dir S.r S.r_pos S.r_pair_cap x

theorem meeting_bound_from_analytic (S : AldousSetup Q)
    (hmix : ∀ x, totalVariation (fun z ↦ heat (rateLap S.w S.a) (4*S.B) x z) S.w ≤ 1/8)
    (hstation : (∑ x, pairMass S.w x *
      (KernelCompare.kernel
        (UniformizedSemigroup.killedMatrix (pairUniform S.w S.a S.r) PairHitting.diagonal)
        (S.r * S.B) *ᵥ SetSeries.alive PairHitting.diagonal) x) ≤ 1/2) :
    ∀ x, S.m x ≤ 40 * ((Fintype.card V : ℝ) - 1) * S.H := by
  intro x
  have hh := pair_mean_le_of_mix_success S.w S.a S.m S.w_pos S.a_nonneg S.a_balanced S.w_sum
    S.m_dir S.r S.r_pos S.r_pair_cap S.B S.B_pos hmix hstation x
  unfold B at hh
  linarith

end AldousSetup

/-- All auxiliary finite structures are constructed from exactly the signed
    generator, path irreducibility, and a state count at least two. -/
theorem exists_aldous_setup (Q : V → V → ℝ) (hQ : IsGenerator Q)
    (hi : PathIrreducible (jumpRates Q)) (hn : 1 < Fintype.card V) :
    Nonempty (AldousSetup Q) := by
  have hne : ∃ x y : V, x ≠ y := Fintype.one_lt_card_iff.mp hn
  obtain ⟨x, y, hxy⟩ := hne
  let : Nonempty V := ⟨x⟩
  obtain ⟨w, hw, hsum, hstat⟩ := exists_positive_signed_stationary Q hQ hi
  obtain ⟨h, hs, H, hd, hsd, hHpos, hmax, hH, hsH⟩ :=
    signed_generator_hitting_max Q w hQ hw hsum hstat hi ⟨x,y,hxy⟩
  let a := jumpFlow w (jumpRates Q)
  have ha : ∀ x z, 0 ≤ a x z :=
    fun x z ↦ mul_nonneg (hw x).le (jumpRates_nonneg Q hQ x z)
  have hi' : PathIrreducible (fun x z ↦ a x z / w x) := by
    have he : (fun x z ↦ a x z / w x) = jumpRates Q := by
      funext x z
      unfold a jumpFlow
      field_simp [ne_of_gt (hw x)]
    rwa [he]
  obtain ⟨m, hm⟩ := pair_weighted_solution w a hw ha hi' x
  obtain ⟨r, hr, hcap, hpaircap⟩ := pair_clock_exists w a hw ha
  exact ⟨⟨w,h,hs,m,H,r,hQ,hn,hw,hsum,hstat,hd,hsd,hHpos,hmax,hH,hsH,hm,hr,hcap,hpaircap⟩⟩

end KiwiLean.S0001.Cut

#print axioms KiwiLean.S0001.Cut.exists_aldous_setup
#print axioms KiwiLean.S0001.Cut.AldousSetup.actual_hitting_series
#print axioms KiwiLean.S0001.Cut.AldousSetup.actual_meeting_series
#print axioms KiwiLean.S0001.Cut.AldousSetup.meeting_bound_from_analytic
