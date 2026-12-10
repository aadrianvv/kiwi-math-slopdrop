import KiwiLean.Wave36_5Induction
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Abel

namespace KiwiLean.Wave36_5Hilbert
open Finset
open KiwiLean.Wave36_5Induction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def energy (n : ℕ) (f : Equiv.Perm (Fin (n+1)) → E) : ℝ :=
  ∑ p, ∑ j : Fin n, edgeWeight (n+1) (j.val+1) * ‖f (p*adjSwap j)-f p‖^2

/-- Finite orthogonal coordinates extend the scalar gap and its equality
characterization to any real inner product space, without a dimension bound. -/
theorem poincare_rigidity (n : ℕ) (hn : 0 < n) (f : Equiv.Perm (Fin (n+1)) → E)
    (hf : ∑ p, f p = 0) :
    4*(∑ p, ‖f p‖^2) ≤ energy n f ∧
      (energy n f = 4*(∑ p, ‖f p‖^2) → ∃ c : Fin (n+1) → E,
        ∀ p, f p = ∑ i : Fin (n+1), ((i.val:ℝ)-(n:ℝ)/2) • c (p i)) := by
  classical
  let U := Submodule.span ℝ (Set.range f)
  let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ U
  let g (p : Equiv.Perm (Fin (n+1))) : U := ⟨f p,Submodule.subset_span ⟨p,rfl⟩⟩
  let c (a : Fin (Module.finrank ℝ U)) (p : Equiv.Perm (Fin (n+1))) : ℝ := b.repr (g p) a
  have g0 : ∑ p, g p = 0 := by
    apply Subtype.ext
    simpa [g] using hf
  have c0 (a) : ∑ p, c a p = 0 := by
    change (∑ p, (b.repr (g p)) a) = 0
    rw [← Finset.sum_apply,← WithLp.ofLp_sum, ← map_sum, g0,map_zero]
    rfl
  have norm_g (p) : ‖f p‖^2 = ∑ a, (c a p)^2 := by
    change ‖g p‖^2 = _
    rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  have norm_sub (p q) : ‖f p-f q‖^2 = ∑ a, (c a p-c a q)^2 := by
    change ‖g p-g q‖^2 = _
    rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq, map_sub]
    rfl
  have eN : (∑ p, ‖f p‖^2) = ∑ a, ∑ p, (c a p)^2 := by
    simp_rw [norm_g]
    exact sum_comm
  have eE : energy n f = ∑ a, permEnergy n (c a) := by
    unfold energy permEnergy energySmall
    simp only [norm_sub,mul_sum]
    let F (p : Equiv.Perm (Fin (n+1))) (j : Fin n) (a : Fin (Module.finrank ℝ U)) :=
      edgeWeight (n+1) (j.val+1)*(c a (p*adjSwap j)-c a p)^2
    change (∑ p, ∑ j, ∑ a, F p j a) = ∑ a, ∑ p, ∑ j, F p j a
    calc
      _ = ∑ p, ∑ a, ∑ j, F p j a := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  have h (a) := interchange_poincare n (c a) (c0 a)
  constructor
  · rw [eN,eE,mul_sum]
    exact sum_le_sum (fun a _ => (h a).1)
  · intro eq
    rw [eN,eE,mul_sum] at eq
    have H (a) : permEnergy n (c a)=4*(∑ p, (c a p)^2) := by
      let F a := permEnergy n (c a)-4*(∑ p, (c a p)^2)
      have hn (a) : 0≤F a := sub_nonneg.mpr (h a).1
      have F0 : ∑ a, F a = 0 := by simp only [F,sum_sub_distrib,eq,sub_self]
      have fa := single_le_sum (f:=F) (fun a _ => hn a) (mem_univ a)
      rw [F0] at fa
      exact sub_eq_zero.mp (le_antisymm fa (hn a))
    have L (a) := interchange_linear_rigidity n hn (c a) (c0 a) (H a)
    choose d hd using L
    let C (i : Fin (n+1)) : U := b.repr.symm (WithLp.toLp 2 (fun a => d a i))
    refine ⟨fun i => (C i:E),fun p => ?_⟩
    change (g p:E) = _
    have G : g p = ∑ i : Fin (n+1), ((i.val:ℝ)-(n:ℝ)/2) • C (p i) := by
      apply b.repr.injective
      rw [map_sum]
      ext a
      change c a p = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [map_smul]
      simpa [C,mul_comm] using hd a p
    rw [G]
    simp

#print axioms poincare_rigidity

/-- The reversal average bound once a graph is embedded with edge lengths at
most one. This statement even holds for any fixed permutation of the vertices. -/
theorem exists_short_relabelled_pair (n : ℕ) (hn : 0 < n)
    (f : Equiv.Perm (Fin (n+1)) → E)
    (edge : ∀ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n,
      ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (r : Equiv.Perm (Equiv.Perm (Fin (n+1)))) :
    ∃ p, ‖f (r p)-f p‖^2 ≤ ∑ j : Fin n, edgeWeight (n+1) (j.val+1) := by
  let V := Equiv.Perm (Fin (n+1))
  let N := Fintype.card V
  have np : 0 < (N:ℝ) := by
    change 0 < (Fintype.card V:ℝ)
    exact_mod_cast Fintype.card_pos
  let m := (N:ℝ)⁻¹ • (∑ p : V, f p)
  let g (p : V) := f p-m
  have h0 : ∑ p, g p = 0 := by
    have e : (N:ℝ) • m = ∑ p : V, f p := by
      unfold m
      rw [smul_smul,mul_inv_cancel₀ np.ne',one_smul]
    simp only [g,sum_sub_distrib,sum_const,card_univ]
    change (∑ p : V, f p) - N • m = _
    rw [← Nat.cast_smul_eq_nsmul ℝ,e,sub_self]
  have sub_eq (p q : V) : g p-g q = f p-f q := by unfold g; abel
  have ht := (poincare_rigidity n hn g h0).1
  let W := ∑ j : Fin n, edgeWeight (n+1) (j.val+1)
  have he : energy n g ≤ (N:ℝ)*W := by
    unfold energy
    rw [show (N:ℝ)*W = ∑ _ : V, W by simp [N]]
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro j _
    rw [sub_eq]
    have hn' : 0 ≤ edgeWeight (n+1) (j.val+1) := by
      unfold edgeWeight
      have jh : (j.val+1:ℕ) ≤ n+1 := by omega
      have hR : ((j.val+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast jh
      positivity
    have en : ‖f (p*adjSwap j)-f p‖^2 ≤ 1 := by
      nlinarith [edge p j,norm_nonneg (f (p*adjSwap j)-f p)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left en hn'
  have hb : (∑ p : V, ‖f (r p)-f p‖^2) ≤ 4*(∑ p : V, ‖g p‖^2) := by
    have E : (∑ p : V, (2*‖g (r p)‖^2+2*‖g p‖^2)) = 4*(∑ p : V, ‖g p‖^2) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      rw [Equiv.sum_comp r (fun p => ‖g p‖^2)]
      ring
    rw [← E]
    apply sum_le_sum
    intro p _
    rw [← sub_eq]
    have hh := norm_sub_le (g (r p)) (g p)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith [sq_nonneg (‖g (r p)‖-‖g p‖)]
  have hs := hb.trans (ht.trans he)
  by_contra! h
  have c : (∑ _ : V, W) < ∑ p : V, ‖f (r p)-f p‖^2 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun p _ => h p)
  have e : (∑ _ : V, W) = (N:ℝ)*W := by simp [N]
  rw [e] at c
  exact (not_lt_of_ge hs c)

#print axioms exists_short_relabelled_pair

theorem weight_total (n : ℕ) :
    (∑ j : Fin n, edgeWeight (n+1) (j.val+1)) =
      ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => edgeWeight (n+1) (j+1))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have wdiff (j : ℕ) : edgeWeight (n+1+1) (j+1) = edgeWeight (n+1) (j+1) + ((j:ℝ)+1) := by
      unfold edgeWeight
      push_cast
      ring
    simp_rw [wdiff,sum_add_distrib,ih]
    simp only [sum_const,card_range,nsmul_eq_mul,range_cast_sum,Nat.cast_succ,edgeWeight]
    ring

/-- For reversal, the analytic part supplies the exact sharp upper bound on
the squared distance of at least one pair, conditional only on edge normalization. -/
theorem antipodal_pair_bound (n : ℕ) (hn : 0 < n)
    (f : Equiv.Perm (Fin (n+1)) → E)
    (edge : ∀ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n,
      ‖f (p*adjSwap j)-f p‖ ≤ 1) :
    ∃ p : Equiv.Perm (Fin (n+1)), ‖f (p*Fin.revPerm)-f p‖^2 ≤
      ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6 := by
  rw [← weight_total]
  exact exists_short_relabelled_pair n hn f edge (Equiv.mulRight Fin.revPerm)

#print axioms antipodal_pair_bound
end KiwiLean.Wave36_5Hilbert
