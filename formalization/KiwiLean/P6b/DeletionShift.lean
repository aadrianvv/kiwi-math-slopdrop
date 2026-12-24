import KiwiLean.P6b.DeletionDensity

/-! P6b §3. Uniform control of the density shift before choosing a
subsequence on which the deleted vertices' nondegrees converge. -/
namespace KiwiLean.P6b.Deletion
open Finset Filter KiwiLean.P6a
open scoped Topology
noncomputable section

/-- All denominators in these bounds use the original order n. -/
theorem shift_bound {n c x y r d : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c ≤ n)
    (hy : 0 ≤ y ∧ y ≤ 1) (hr : c ≤ r ∧ r ≤ c*n)
    (hd : 0 ≤ d ∧ d ≤ 2*c)
    (he : (n-c)^2*y + 2*r = n^2*x+d) :
    |y-x| ≤ 2*c/n := by
  have hh : 0 ≤ 2*c*n-c^2 := by nlinarith [mul_le_mul_of_nonneg_left hcn hc]
  have hlo := mul_nonneg hh hy.1
  have hhi := mul_nonneg hh (sub_nonneg.mpr hy.2)
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc,← sq,← abs_of_nonneg (sq_nonneg n),← abs_mul,abs_le]
  constructor
  · linarith only [he,hlo,hr.2,hd.1]
  · linarith only [he,hhi,hr.1,hd.2,sq_nonneg c]

/-- Useful even in record-selection arguments: the bound alone gives
the same limiting density, without nondegree convergence. -/
theorem limit_of_shift {n x y : ℕ → ℝ} {p L : ℝ}
    (hn : Tendsto n atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (h : ∀ᶠ i in atTop, |y i-x i| ≤ L/n i) : Tendsto y atTop (𝓝 p) := by
  have hδ : Tendsto (fun i ↦ y i-x i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) h (hn.const_div_atTop L)
  have he := hδ.add hx
  simpa only [sub_add_cancel,zero_add] using he

variable {V : Type} [Fintype V]

theorem density_range (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ density G ∧ density G ≤ 1 := by
  by_cases hn : Fintype.card V = 0
  · simp [density,hn]
  have hp : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h := card_le_univ (orderedMiss G)
  rw [Fintype.card_prod,← sq] at h
  change 0 ≤ ((orderedMiss G).card : ℝ)/(Fintype.card V : ℝ)^2 ∧
    ((orderedMiss G).card : ℝ)/(Fintype.card V : ℝ)^2 ≤ 1
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩

theorem nondegree_range (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    1 ≤ (closedNondegree G u : ℝ) ∧ (closedNondegree G u : ℝ) ≤ Fintype.card V := by
  have h₁ : 1 ≤ closedNondegree G u :=
    card_pos.mpr ⟨u,mem_missedBy.mpr (G.loopless.irrefl u)⟩
  have h₂ : closedNondegree G u ≤ Fintype.card V := card_le_univ _
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

variable [DecidableEq V]

theorem shift_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] :
    |density (dropVertex G u)-density G| ≤ 2/(Fintype.card V : ℝ) := by
  have hr := nondegree_range G u
  have hn := hr.1.trans hr.2
  have hh := shift_bound (c := 1) (by linarith) zero_le_one hn
    (density_range (dropVertex G u)) (by simpa only [one_mul] using hr)
    (by norm_num) (density_delete_mul G u)
  simpa only [mul_one] using hh

theorem shift_two (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (dropVertex G u).Adj] (v : Rest u)
    [DecidableRel (dropVertex (dropVertex G u) v).Adj] :
    |density (dropVertex (dropVertex G u) v)-density G| ≤ 4/(Fintype.card V : ℝ) := by
  have hr := nondegree_range G u
  have hs := nondegree_range G v.val
  have hn : (2 : ℝ) ≤ Fintype.card V := by
    let _ : Nonempty (Rest u) := ⟨v⟩
    have hh := Fintype.card_pos (α := Rest u)
    rw [rest_card] at hh
    exact_mod_cast (show 2 ≤ Fintype.card V by omega)
  let d : ℝ := 2+2*(if G.Adj v.val u then 0 else 1)
  have hd : 0 ≤ d ∧ d ≤ 2*2 := by unfold d; split <;> norm_num
  have hh := shift_bound (n := (Fintype.card V : ℝ)) (c := 2)
    (r := (closedNondegree G u : ℝ)+closedNondegree G v.val) (x := density G)
    (by linarith) (by norm_num) hn (density_range (dropVertex (dropVertex G u) v))
    (by constructor <;> linarith [hr.1,hr.2,hs.1,hs.2]) hd
    (by simpa only [d,add_assoc] using density_delete_two G u v)
  norm_num at hh
  exact hh

#print axioms shift_one
#print axioms shift_two
#print axioms limit_of_shift
end
end KiwiLean.P6b.Deletion
