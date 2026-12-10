module

public import KiwiLean.Wave56_7Spectral
public import KiwiLean.Wave56_7EvenFraction
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-step interlacing through the positive residues of the equal-degree quotient
`eulerC (k+2) / ((X²−1) * eulerC k)`. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial Finset Filter
open scoped Topology

/-- The lower Eulerian polynomial with both endpoints adjoined as roots. -/
noncomputable def eulerEdge (k : ℕ) : ℝ[X] := (X^2-1)*eulerC k

private theorem eulerEdge_derivative (k : ℕ) :
    (eulerEdge k).derivative = eulerC (k+1) :=
  (eulerStep_derivative (eulerC k)).symm

theorem eulerEdge_eval (k : ℕ) (x : ℝ) :
    (eulerEdge k).eval x = (x^2-1)*(eulerC k).eval x := by
  simp [eulerEdge]

private theorem derive_ratio_expansion (F G : ℝ[X]) (s : Finset ℝ) (c : ℝ) (ρ : ℝ → ℝ)
    {x : ℝ} (hx : F.eval x ≠ 0) (hxs : ∀ p ∈ s, x^2 ≠ p^2)
    (hexp : ∀ z, F.eval z ≠ 0 →
      G.eval z / F.eval z = c + ∑ p ∈ s, ρ p/(z^2-p^2)) :
    (G.derivative.eval x*F.eval x-G.eval x*F.derivative.eval x)/(F.eval x)^2 =
      -(2*x) * ∑ p ∈ s, ρ p/(x^2-p^2)^2 := by
  have hterm (p : ℝ) (hp : p ∈ s) :
      HasDerivAt (fun z : ℝ => ρ p/(z^2-p^2))
        (-(2*x)*(ρ p/(x^2-p^2)^2)) x := by
    have hp' := sub_ne_zero.mpr (hxs p hp)
    have hh := (hasDerivAt_const x (ρ p)).div ((hasDerivAt_pow 2 x).sub_const (p^2)) hp'
    convert hh using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
    ring
  have hsum := (HasDerivAt.fun_sum fun p hp => hterm p hp).const_add c
  have heq : (fun z : ℝ => c+∑ p ∈ s, ρ p/(z^2-p^2)) =ᶠ[𝓝 x]
      (fun z => G.eval z/F.eval z) := by
    filter_upwards [F.continuous.continuousAt.eventually_ne hx] with z hz
    exact (hexp z hz).symm
  rw [Finset.mul_sum]
  exact ((G.hasDerivAt x).div (F.hasDerivAt x) hx).unique (hsum.congr_of_eventuallyEq heq.symm)

private theorem positive_next_value (F G : ℝ[X]) (s : Finset ℝ) (c : ℝ) (ρ : ℝ → ℝ)
    {x : ℝ} (hx : F.eval x ≠ 0) (hx' : 0 < x) (hxs : ∀ p ∈ s, x^2 ≠ p^2)
    (hF' : F.derivative.eval x = 0) (hc : 0 < c)
    (hρ : ∀ p ∈ s, 0 < ρ p) (hp : ∀ p ∈ s, 0 < p ∧ p ≤ 1)
    (hexp : ∀ z, F.eval z ≠ 0 →
      G.eval z / F.eval z = c + ∑ p ∈ s, ρ p/(z^2-p^2)) :
    0 < (eulerStep G).eval x / F.eval x := by
  have hdiff := derive_ratio_expansion F G s c ρ hx hxs hexp
  rw [hF', mul_zero, sub_zero] at hdiff
  have hdiff' : G.derivative.eval x/F.eval x = -(2*x)*∑ p ∈ s, ρ p/(x^2-p^2)^2 := by
    rw [← hdiff]
    field_simp
  have hsum :
      (∑ p ∈ s, ρ p/(x^2-p^2))-(x^2-1)*(∑ p ∈ s, ρ p/(x^2-p^2)^2) =
        ∑ p ∈ s, ρ p*(1-p^2)/(x^2-p^2)^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp'
    field_simp [sub_ne_zero.mpr (hxs p hp')]
    ring
  have hnonneg : 0 ≤ ∑ p ∈ s, ρ p*(1-p^2)/(x^2-p^2)^2 := by
    refine sum_nonneg fun p hmem => ?_
    obtain ⟨hp0, hp1⟩ := hp p hmem
    have hsq : 0 ≤ 1-p^2 := by nlinarith
    exact div_nonneg (mul_nonneg (hρ p hmem).le hsq) (sq_nonneg _)
  have hval : (eulerStep G).eval x/F.eval x =
      (2*x)*(c+∑ p ∈ s, ρ p*(1-p^2)/(x^2-p^2)^2) := by
    simp only [eulerStep, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C]
    rw [add_div, mul_div_assoc, mul_div_assoc,
      hdiff', hexp x hx]
    rw [← hsum]
    ring
  rw [hval]
  exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hc hnonneg)


private theorem eulerC_eval_mul_next_derivative_pos (k : ℕ) {x : ℝ}
    (hx : (eulerC (k+1)).eval x = 0) :
    0 < (eulerC k).eval x * (eulerC (k+1)).derivative.eval x := by
  let a := eulerRoot (k+1)
  let b := eulerRoot k
  have ha := isEulerRootEnum_eulerRoot (k+1)
  have hb := isEulerRootEnum_eulerRoot k
  obtain ⟨i, rfl⟩ := ha.mem_roots_iff.mp ((mem_roots (eulerC_ne_zero (k+1))).mpr hx)
  have hca : 0 < (((k+1)+1).factorial : ℝ) := by positivity
  have hcb : 0 < ((k+1).factorial : ℝ) := by positivity
  have hw := residueWeight_pos (a := a) (b := b) ⟨ha.strictMono, eulerRoot_interlaces k⟩ hca hcb i
  rw [← hb.eq_nodal] at hw
  unfold residueWeight at hw
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)] at hw
  have hder : (eulerC (k+1)).derivative.eval (a i) =
      (((k+1)+1).factorial : ℝ) * (Lagrange.nodal univ a).derivative.eval (a i) := by
    rw [ha.eq_nodal, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  rw [← div_eq_mul_inv, div_div, mul_comm _ (((k+1)+1).factorial : ℝ), ← hder] at hw
  rcases div_pos_iff.mp hw with h | h
  · exact mul_pos h.1 h.2
  · exact mul_pos_of_neg_of_neg h.1 h.2

private theorem eulerEdge_derivative_eval_of_root (k : ℕ) {x : ℝ} (hx : (eulerC k).eval x = 0) :
    (eulerEdge k).derivative.eval x = (x^2-1)*(eulerC k).derivative.eval x := by
  simp only [eulerEdge, derivative_mul, eval_add, eval_mul, hx, mul_zero, zero_add,
    eval_sub, eval_pow, eval_X, eval_one]

private theorem edge_at_next_root (k : ℕ) {x : ℝ} (hx : (eulerC (k+1)).eval x = 0)
    (hxu : x^2 < 1) :
    0 < (eulerEdge k).eval x * (eulerEdge (k+1)).derivative.eval x := by
  rw [eulerEdge_eval, eulerEdge_derivative_eval_of_root (k+1) hx]
  rw [show (x^2-1)*(eulerC k).eval x*((x^2-1)*(eulerC (k+1)).derivative.eval x)
    = (x^2-1)^2*((eulerC k).eval x * (eulerC (k+1)).derivative.eval x) by ring]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxu.ne)) (eulerC_eval_mul_next_derivative_pos k hx)

private def PositiveEdgeResidues (k : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → (eulerEdge k).eval x = 0 →
    0 < (eulerC (k+2)).eval x * (eulerEdge k).derivative.eval x

private theorem positive_edge_residues_zero : PositiveEdgeResidues 0 := by
  intro x hx hroot
  have he : x^2 = 1 := by
    have hs : x^2 - 1 = 0 := by
      simpa only [eulerEdge_eval, eulerC.eq_1, eval_one, mul_one] using hroot
    linarith
  have h1 : x = 1 := by nlinarith
  subst x
  rw [eulerEdge_derivative, eulerC_eval_one, eulerC_eval_one]
  positivity


private theorem positive_edge_residues_succ (k : ℕ) (s : Finset ℝ) (c : ℝ) (ρ : ℝ → ℝ)
    (hc : 0 < c) (hρ : ∀ p ∈ s, 0 < ρ p) (hp : ∀ p ∈ s, 0 < p ∧ p ≤ 1)
    (hroot : ∀ p ∈ s, (eulerEdge k).eval p = 0)
    (hexp : ∀ z, (eulerEdge k).eval z ≠ 0 →
      (eulerC (k+2)).eval z/(eulerEdge k).eval z = c + ∑ p ∈ s, ρ p/(z^2-p^2)) :
    PositiveEdgeResidues (k+1) := by
  intro x hx hF
  rw [eulerEdge_eval] at hF
  rcases mul_eq_zero.mp hF with hD | hmid
  · have h1 : x = 1 := by nlinarith
    subst x
    rw [eulerEdge_derivative, eulerC_eval_one, eulerC_eval_one]
    positivity
  · have hxu : x < 1 := (eulerRootsFinset_mem_Ioo (mem_eulerRootsFinset.mpr hmid)).2
    have hpair := edge_at_next_root k hmid (show x^2 < 1 by nlinarith)
    have hxF : (eulerEdge k).eval x ≠ 0 := (mul_ne_zero_iff.mp hpair.ne').1
    have hxs (p : ℝ) (hps : p ∈ s) : x^2 ≠ p^2 := by
      intro h
      have he : x = p := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right
        (by linarith [(hp p hps).1])
      exact hxF (he ▸ hroot p hps)
    have hz : (eulerEdge k).derivative.eval x = 0 := by rwa [eulerEdge_derivative]
    have hval : 0 < (eulerC (k+1+2)).eval x/(eulerEdge k).eval x :=
      positive_next_value _ _ s c ρ hxF hx hxs hz hc hρ hp hexp
    have h := mul_pos hval hpair
    convert h using 1
    field_simp

noncomputable def edgePoles (k : ℕ) : Finset ℝ := insert 1 (eulerPositiveRoots k)

theorem mem_edgePoles {k : ℕ} {p : ℝ} :
    p ∈ edgePoles k ↔ 0 < p ∧ (eulerEdge k).eval p = 0 := by
  rw [edgePoles, mem_insert, mem_eulerPositiveRoots, eulerEdge_eval, mul_eq_zero]
  constructor
  · rintro (rfl | hp)
    · norm_num
    · exact ⟨hp.1, Or.inr hp.2⟩
  · rintro ⟨hp, h | h⟩
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨hp, h⟩

private theorem edgePoles_bound (k : ℕ) (p : ℝ) (hp : p ∈ edgePoles k) :
    0 < p ∧ p ≤ 1 := by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · norm_num
  · exact ⟨(mem_eulerPositiveRoots.mp hp).1,
      (eulerRootsFinset_mem_Ioo (mem_eulerRootsFinset.mpr (mem_eulerPositiveRoots.mp hp).2)).2.le⟩

private theorem mirrored_edgePoles (k : ℕ) :
    mirroredRoots (edgePoles k) (eulerHasZero k) = insert 1 (insert (-1) (eulerRootsFinset k)) := by
  rw [← eulerRoots_eq_mirrored]
  ext x
  simp [mirroredRoots, edgePoles, or_left_comm]

private theorem eulerEdge_factor (k : ℕ) :
    eulerEdge k = C ((k+1).factorial : ℝ) *
      Lagrange.nodal (mirroredRoots (edgePoles k) (eulerHasZero k)) id := by
  have hp : (1 : ℝ) ∉ eulerRootsFinset k := by
    rw [mem_eulerRootsFinset, eulerC_eval_one]
    positivity
  have hn : (-1 : ℝ) ∉ eulerRootsFinset k := by
    rw [mem_eulerRootsFinset, eulerC_eval_neg_one]
    positivity
  have hpn : (1 : ℝ) ∉ insert (-1) (eulerRootsFinset k) := by norm_num [hp]
  rw [eulerEdge, eulerC_eq_mirrored_nodal, eulerRoots_eq_mirrored, mirrored_edgePoles,
    Lagrange.nodal_insert_eq_nodal hpn, Lagrange.nodal_insert_eq_nodal hn]
  simp only [id_eq, map_one, map_neg]
  ring

private theorem eulerEdge_card (k : ℕ) :
    (mirroredRoots (edgePoles k) (eulerHasZero k)).card = k+2 := by
  have hp : (1 : ℝ) ∉ eulerRootsFinset k := by rw [mem_eulerRootsFinset, eulerC_eval_one]; positivity
  have hn : (-1 : ℝ) ∉ eulerRootsFinset k := by
    rw [mem_eulerRootsFinset, eulerC_eval_neg_one]
    positivity
  have hpn : (1 : ℝ) ∉ insert (-1) (eulerRootsFinset k) := by norm_num [hp]
  rw [mirrored_edgePoles, card_insert_of_notMem hpn, card_insert_of_notMem hn, eulerRootsFinset_card]


private theorem euler_edge_expansion_of_pos (k : ℕ) (hpos : PositiveEdgeResidues k) :
    ∃ (c : ℝ) (ρ : ℝ → ℝ), 0 < c ∧ (∀ p ∈ edgePoles k, 0 < ρ p) ∧
      ∀ z, (eulerEdge k).eval z ≠ 0 →
        (eulerC (k+2)).eval z/(eulerEdge k).eval z =
          c + ∑ p ∈ edgePoles k, ρ p/(z^2-p^2) := by
  let s := edgePoles k
  let b := eulerHasZero k
  let c : ℝ := (k+1).factorial
  let G := eulerC (k+2)
  let N := (mirroredRoots s b).card
  have hc : 0 < c := by dsimp [c]; positivity
  have hcard : N = k+2 := eulerEdge_card k
  have hcoeff : 0 < G.coeff N := by
    rw [hcard]
    simpa only [G, Polynomial.leadingCoeff, eulerC_natDegree] using eulerC_leadingCoeff_pos (k+2)
  refine ⟨G.coeff N/c, evenResidue s b c G, div_pos hcoeff hc, ?_, ?_⟩
  · intro p hp
    have hp' := mem_edgePoles.mp hp
    apply evenResidue_pos s b c G hp hp'.1
    rw [← eulerEdge_factor]
    exact hpos p hp'.1 hp'.2
  · intro z hz
    have hN : 0 < N := by omega
    have hdeg : G.natDegree ≤ N := by rw [hcard]; simp [G]
    have hpar : ∀ x, G.eval (-x) = (-1:ℝ)^N * G.eval x := by
      rw [hcard]
      exact eulerC_eval_neg (k+2)
    have hzs (p : ℝ) (hp : p ∈ mirroredRoots s b) : z ≠ p := by
      intro he
      apply hz
      rw [he, eulerEdge_factor, eval_mul, eval_C, Lagrange.eval_nodal,
        Finset.prod_eq_zero hp (by simp), mul_zero]
    rw [eulerEdge_factor]
    exact eval_div_mirrored_eq_const_add_square_residues s
      (fun p hp => (edgePoles_bound k p hp).1) b hc.ne' G hN hdeg hpar hzs

private theorem euler_edge_positive_residues (k : ℕ) : PositiveEdgeResidues k := by
  induction k with
  | zero => exact positive_edge_residues_zero
  | succ k ih =>
    obtain ⟨c, ρ, hc, hρ, h⟩ := euler_edge_expansion_of_pos k ih
    exact positive_edge_residues_succ k (edgePoles k) c ρ hc hρ (edgePoles_bound k)
      (fun p hp => (mem_edgePoles.mp hp).2) h

theorem euler_edge_positive_derivative_product (k : ℕ) (x : ℝ) (hx : 0 < x)
    (hF : (eulerEdge k).eval x = 0) :
    0 < (eulerC (k+2)).eval x*(eulerEdge k).derivative.eval x :=
  euler_edge_positive_residues k x hx hF

theorem euler_edge_expansion (k : ℕ) :
    ∃ (c : ℝ) (ρ : ℝ → ℝ), 0 < c ∧ (∀ p ∈ edgePoles k, 0 < ρ p) ∧
      ∀ z, (eulerEdge k).eval z ≠ 0 →
        (eulerC (k+2)).eval z/(eulerEdge k).eval z =
          c + ∑ p ∈ edgePoles k, ρ p/(z^2-p^2) :=
  euler_edge_expansion_of_pos k (euler_edge_positive_residues k)

#print axioms euler_edge_positive_derivative_product
#print axioms euler_edge_expansion

end KiwiLean.Wave56_7
