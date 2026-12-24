import KiwiLean.R411.SaturatedPieces

/-! # Karlin's endpoint comparison in the high-order ranges

For every cap at least σₙ, the endpoint realizes the largest pointwise
supremum in the indicated ranges. The class uses a Lipschitz bound on
the (n−1)st derivative. The sole norm and Lipschitz constraints on the
representative are those on the closed interval.
-/
noncomputable section
namespace KiwiLean.R411
open Set Spline Collar

theorem Collar.alternant_of_radius {n : ℕ} {L b : ℝ} (hn : 2 ≤ n)
    (hradius : (n:ℝ)*(2*b)^(n-1) < 1) (hL : 2 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) (7/15)) : Alternant n L b := by
  obtain ⟨F,hf⟩ := maximizer_exists (by omega : 0 < n) hL ⟨hb.1.le,by linarith [hb.2]⟩
  obtain ⟨μ,u,h⟩ := support_exists hf
  obtain ⟨l,m,hl,⟨Y,hm,ho,hv⟩,J,hJ,hbound,hs⟩ := saturated_contacts_of_radius h hf.1 hn hradius hb hL
  let c := (-1:ℝ)^(n-1)
  let G := fun t => c*F t
  have hc : |c| = 1 := by simp [c]
  have hc' : c*c = 1 := by rw [←sq,←sq_abs,hc,one_pow]
  have hg : Frozen n L b G := by
    refine ⟨⟨contDiff_const.mul hf.1.1.1,?_,?_⟩,?_⟩
    · intro t ht
      rw [show G t = c*F t from rfl,abs_mul,hc,one_mul]
      exact hf.1.1.2.1 _ ht
    · intro x hx y hy
      unfold G
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,←mul_sub,abs_mul,hc,
        one_mul]
      exact hf.1.1.2.2 _ hx _ hy
    · intro t ht
      unfold G
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,hf.1.2 _ ht]
  refine ⟨G,l,m,Y,hg,hl.2,⟨J,hJ,hbound,?_⟩,hm,ho,?_⟩
  · intro x hx y hy hxy he
    have hc'' : (-1:ℝ)^n = -c := by
      conv => lhs; rw [show n = n-1+1 by omega,pow_succ]
      simp [c]
    unfold G
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,←mul_sub,pow_add,hc'']
    have hv' := hs x hx y hy hxy he
    calc
      _ = -(c*c) * ((-1:ℝ)^(J x) * (iteratedDeriv (n-1) F y - iteratedDeriv (n-1) F x)) := by ring
      _ = _ := by rw [hc',hv']; ring
  · intro i hi
    have he : F (Y i) = c*(-1)^i := hv i hi
    rw [show G (Y i) = c*F (Y i) from rfl,he,←mul_assoc,hc',one_mul]

theorem Collar.alternant_exists {n : ℕ} {L b : ℝ} (hn : 100 ≤ n) (hL : 2 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) (7/15)) : Alternant n L b :=
  Collar.alternant_of_radius (by omega) (radius_test hn hb) hL hb

theorem small_neighborhood {n k : ℕ} {L : ℝ} (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hL : 2 ≤ L) :
    SmallNeighborhood n k L := by
  apply small_of_adjusted hk hr hL
  intro d hd
  apply Pairs.dominance hk hr range hd
  obtain ⟨hl,hu⟩ := adjusted_bounds (by omega) (by omega) hd
  have hb : adjustedWidth n k d ∈ Ioc (0:ℝ) (7/15) :=
    ⟨hd.1.trans hl,hu.trans (width_bounds (by omega) (by omega)).2.2⟩
  exact (alternant_exists (by omega : 100 ≤ n) hL hb).pairs (by omega) hL hb

theorem karlin_high {n k : ℕ} {τ : ℝ} (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : sigma n ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) :=
  karlin_of_small hk hr range hτ fun _ hL => small_neighborhood hk hr range hL

#print axioms Collar.alternant_exists
#print axioms small_neighborhood
#print axioms karlin_high
end KiwiLean.R411
