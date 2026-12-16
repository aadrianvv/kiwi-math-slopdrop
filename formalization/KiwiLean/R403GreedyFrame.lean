import KiwiLean.R403FrameHS

/-!
# R403 Part II: a Parseval resolution from a total family

No measurable field of Hilbert-module bases is needed. Given contractions
Yᵢ with total ranges, visit each i infinitely often. Starting with R₀ = 1,
at a visit put Xₙ = RₙYᵢ, Rₙ₊₁ = Rₙ − XₙXₙ*. The remainder Rₙ stays
a positive contraction and converges strongly to zero.
-/

open Filter Set Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Greedy

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "adj" => ContinuousLinearMap.adjoint

def residue (Y : ℕ → F →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 1
  | n + 1 =>
    let T := residue Y n
    let A := T ∘L Y n.unpair.1
    T - A ∘L adj A

def col (Y : ℕ → F →L[ℂ] H) (n : ℕ) := residue Y n ∘L Y n.unpair.1

variable (Y : ℕ → F →L[ℂ] H)

lemma residue_succ (n : ℕ) :
    residue Y (n+1) = residue Y n - col Y n ∘L adj (col Y n) := by
  rw [residue, col]

lemma adj_residue (n : ℕ) : adj (residue Y n) = residue Y n := by
  induction n with
  | zero =>
    rw [residue, ← ContinuousLinearMap.star_eq_adjoint, star_one]
  | succ n ih =>
    rw [residue_succ, map_sub, ih, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]

lemma adj_col (n : ℕ) : adj (col Y n) = adj (Y n.unpair.1) ∘L residue Y n := by
  rw [col, ContinuousLinearMap.adjoint_comp, adj_residue]

lemma drop (n : ℕ) (u : H) :
    RCLike.re ⟪u, residue Y (n+1) u⟫ =
      RCLike.re ⟪u, residue Y n u⟫ - ‖adj (col Y n) u‖ ^ 2 := by
  rw [residue_succ, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, map_sub,
    ← ContinuousLinearMap.adjoint_inner_left (col Y n), inner_self_eq_norm_sq]

variable (hY : ∀ i, ‖Y i‖ ≤ 1)
include hY

lemma bounds (n : ℕ) (u : H) :
    ‖residue Y n u‖ ^ 2 ≤ RCLike.re ⟪u, residue Y n u⟫ ∧
    RCLike.re ⟪u, residue Y n u⟫ ≤ ‖u‖ ^ 2 := by
  induction n generalizing u with
  | zero => rw [residue, one_apply_eq_self, inner_self_eq_norm_sq]; simp
  | succ n ih =>
    constructor
    · let Z := Y n.unpair.1
      let w := adj (col Y n) u
      have hw : w = adj Z (residue Y n u) := by
        dsimp only [w, Z]
        rw [adj_col, ContinuousLinearMap.comp_apply]
      have hnext : residue Y (n+1) u = residue Y n (u - Z w) := by
        rw [residue_succ, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        rfl
      have hr : RCLike.re ⟪Z w, residue Y (n+1) u⟫ =
          ‖w‖ ^ 2 - RCLike.re ⟪Z w, residue Y n (Z w)⟫ := by
        rw [hnext, map_sub, inner_sub_right, map_sub, ← ContinuousLinearMap.adjoint_inner_right,
          ← hw, inner_self_eq_norm_sq]
      have hl : ‖Z w‖ ≤ ‖w‖ := by
        simpa using Z.le_of_opNorm_le (hY n.unpair.1) w
      have hh := (ih (u - Z w)).1
      rw [← hnext, inner_sub_left, map_sub, hr] at hh
      exact hh.trans (sub_le_self _ (sub_nonneg.mpr ((ih (Z w)).2.trans
        (pow_le_pow_left₀ (norm_nonneg _) hl 2))))
    · rw [drop]
      exact (sub_le_self _ (sq_nonneg _)).trans (ih u).2

omit hY in
lemma cutoff_sum (u : H) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖adj (col Y i) u‖ ^ 2 =
      ‖u‖ ^ 2 - RCLike.re ⟪u, residue Y n u⟫ := by
  induction n with
  | zero => rw [residue, one_apply_eq_self, inner_self_eq_norm_sq]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, drop]
    ring

omit hY [CompleteSpace F] [CompleteSpace H] in
private lemma tendsto_zero_sq {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (h : Tendsto (fun n ↦ ‖f n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

lemma vanishes_on (i : ℕ) (v : F) :
    Tendsto (fun n ↦ residue Y n (Y i v)) atTop (𝓝 0) := by
  let u := Y i v
  let a := fun n ↦ RCLike.re ⟪u, residue Y n u⟫
  have ha : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [a]; rw [drop]; exact sub_le_self _ (sq_nonneg _)
  have hp (n) : 0 ≤ a n := (sq_nonneg _).trans (bounds Y hY n u).1
  have h := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n,rfl⟩; exact hp n⟩
  have hc : Tendsto (fun n ↦ adj (col Y n) u) atTop (𝓝 0) := by
    apply tendsto_zero_sq
    have hh := h.sub (h.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hh
    refine hh.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [a, Function.comp_apply]
    rw [drop, sub_sub_cancel]
  have hi : Tendsto (Nat.pair i) atTop atTop := tendsto_atTop_mono
    (f := fun n ↦ n) (Nat.right_le_pair i) tendsto_id
  have hh : Tendsto (a ∘ Nat.pair i) atTop (𝓝 0) := by
    have hx := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (hc.comp hi)
    have ht := (RCLike.continuous_re.tendsto _).comp hx
    rw [inner_zero_right, map_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply, a, adj_col, Nat.unpair_pair, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, u]
  have hz : Tendsto a atTop (𝓝 0) := (tendsto_nhds_unique (h.comp hi) hh) ▸ h
  exact tendsto_zero_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hz (fun _ ↦ sq_nonneg _) (fun n ↦ (bounds Y hY n u).1))

omit hY [CompleteSpace F] [CompleteSpace H] in
private def decays (D : ℕ → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {u | Tendsto (fun n ↦ D n u) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Tendsto _ _ _ at hx hy ⊢
    simpa only [map_add, zero_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto _ _ _ at hx ⊢
    simpa only [map_smul, smul_zero] using hx.const_smul c

lemma parseval (total : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ i v, Y i v ∈ S) → ∀ u, u ∈ S)
    (u : H) : HasSum (fun n ↦ ‖adj (col Y n) u‖ ^ 2) (‖u‖ ^ 2) := by
  let S := decays (residue Y)
  have hc : IsClosed (S : Set H) := by
    apply isClosed_of_closure_subset
    intro x hx
    change Tendsto (fun n ↦ residue Y n x) atTop (𝓝 0)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos hε)
    change Tendsto (fun n ↦ residue Y n y) atTop (𝓝 0) at hy
    filter_upwards [Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε)] with n hn
    have hl := bounds Y hY n (x-y)
    have hle : dist (residue Y n x) (residue Y n y) ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hl.1.trans hl.2)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (hle.trans_lt hxy) hn).trans_eq (add_halves ε))
  have hz : Tendsto (fun n ↦ residue Y n u) atTop (𝓝 0) :=
    total S hc (vanishes_on Y hY) u
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  simp_rw [cutoff_sum]
  have hi := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hz
  have hr := (RCLike.continuous_re.tendsto _).comp hi
  simpa only [inner_zero_right, map_zero, sub_zero, Function.comp_def] using
    (tendsto_const_nhds (x := ‖u‖ ^ 2)).sub hr

#print axioms parseval

end KiwiLean.R403.Greedy
