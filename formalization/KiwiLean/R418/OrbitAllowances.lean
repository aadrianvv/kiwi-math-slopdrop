import KiwiLean.R418.NormalizedOrbitBounds
/-! Genuine lower-rate integer allowances and their ordinary/exponential convergence
just inside the putative growth disk. These analytic facts do not postulate local orbit bounds. -/
namespace KiwiLean.R418
open Finset Filter
open scoped NNReal ENNReal Topology
noncomputable def tupleAllowance (G α : Type*) [Group G] [MulAction G α] (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.floor (markerEntropy n *
    ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1)*(n.factorial:ℝ))

noncomputable def setAllowance (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.floor (markerEntropy n *
    ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1))

variable {α : Type*}

theorem local_tuple_allowance_series (G : Subgroup (Equiv.Perm α)) (z : ℝ≥0)
    (small : ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)*(z:ℝ)<1) :
    Summable (fun j : ℕ => ((tupleAllowance G α j+1:ℕ):ℝ≥0)*z^j/(j.factorial:ℝ≥0)) := by
  let a : ℝ := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let w := a*(z:ℝ)
  have ha : 0≤a := NNReal.coe_nonneg _
  have hw : 0≤w := mul_nonneg ha z.2
  have hw' : ‖w‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hw]
  have sg := summable_geometric_of_lt_one hw (show w<1 from small)
  have sn : Summable (fun j : ℕ=>(j:ℝ)*w^j) := by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hw'
  have sPoly : Summable (fun j : ℕ=>Real.exp 1*a*((j:ℝ)+1)*w^j) :=
    ((sn.add sg).mul_left (Real.exp 1*a)).congr (fun _=>by ring)
  have maj := sPoly.add (Real.summable_pow_div_factorial (z:ℝ))
  apply NNReal.summable_coe.mp
  apply Summable.of_norm_bounded_eventually_nat maj
  filter_upwards [eventually_gt_atTop 0] with j hj
  have ent : 0≤markerEntropy j := by unfold markerEntropy; positivity
  have hfac : (0:ℝ)<j.factorial := by exact_mod_cast j.factorial_pos
  have bound : (tupleAllowance G α j:ℝ) ≤ Real.exp 1*((j:ℝ)+1)*a^(j+1)*j.factorial := by
    rw [tupleAllowance,ite_eq_right hj.ne']
    have f := Nat.floor_le (mul_nonneg (mul_nonneg ent (pow_nonneg ha (j+1))) hfac.le)
    exact f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (marker_entropy_le_exp hj) (pow_nonneg ha _)) hfac.le)
  have first : (tupleAllowance G α j : ℝ)*(z:ℝ)^j/j.factorial ≤ Real.exp 1*a*((j:ℝ)+1)*w^j := by
    apply (div_le_iff₀ hfac).mpr
    calc (tupleAllowance G α j:ℝ)*(z:ℝ)^j ≤ (Real.exp 1*((j:ℝ)+1)*a^(j+1)*j.factorial)*(z:ℝ)^j := mul_le_mul_of_nonneg_right bound (pow_nonneg z.2 _)
         _ = _ := by dsimp only [w]; rw [mul_pow,pow_succ]; ring
  rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
  push_cast
  simpa [add_mul,add_div] using add_le_add first (le_refl ((z:ℝ)^j/j.factorial))

variable [DecidableEq α]

theorem actual_set_liminf_one_le [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (SetOrbits G α n)) : 1≤liminf (rootRate (setOrbitSeq G α)) atTop := by
  calc (1 : ℝ≥0∞) = liminf (fun _ : ℕ=> (1:ℝ≥0∞)) atTop := by simp
       _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => by
         let : Finite (SetOrbits G α n) := oligo n
         let p : Fin n ↪ α := Fin.valEmbedding.trans (Infinite.natEmbedding α)
         let : Nonempty (SetOrbits G α n) := ⟨Quotient.mk _ (Set.powersetCard.ofFinEmb n α p)⟩
         change ((1:ℝ≥0):ℝ≥0∞) ≤ _
         apply ENNReal.coe_le_coe.mpr
         apply NNReal.one_le_rpow _ (by positivity)
         change 1≤(Nat.card (SetOrbits G α n):ℝ≥0)
         exact_mod_cast (Nat.card_pos (α:=SetOrbits G α n)))

theorem local_set_allowance_series (G : Subgroup (Equiv.Perm α)) (z : ℝ≥0) (hz : z<1)
    (small : ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)*(z:ℝ)<1) :
    Summable (fun j : ℕ=>((setAllowance G α j+1:ℕ):ℝ≥0)*z^j) := by
  let d : ℝ := (liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal
  let w := d*(z:ℝ)
  have hd : 0≤d := NNReal.coe_nonneg _
  have hw : 0≤w := mul_nonneg hd z.2
  have hw' : ‖w‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hw]
  have sg := summable_geometric_of_lt_one hw (show w<1 from small)
  have sn : Summable (fun j : ℕ=>(j:ℝ)*w^j) := by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hw'
  have sp : Summable (fun j : ℕ=>Real.exp 1*d*((j:ℝ)+1)*w^j) :=
    ((sn.add sg).mul_left (Real.exp 1*d)).congr (fun _=>by ring)
  have geom := summable_geometric_of_lt_one z.2 (show (z:ℝ)<1 from hz)
  apply NNReal.summable_coe.mp
  apply Summable.of_norm_bounded_eventually_nat (sp.add geom)
  filter_upwards [eventually_gt_atTop 0] with j hj
  have ent : 0≤markerEntropy j := by unfold markerEntropy; positivity
  have bound : (setAllowance G α j:ℝ) ≤ Real.exp 1*((j:ℝ)+1)*d^(j+1) := by
    rw [setAllowance,ite_eq_right hj.ne']
    exact (Nat.floor_le (mul_nonneg ent (pow_nonneg hd _))).trans
      (mul_le_mul_of_nonneg_right (marker_entropy_le_exp hj) (pow_nonneg hd _))
  have first : (setAllowance G α j:ℝ)*(z:ℝ)^j ≤ Real.exp 1*d*((j:ℝ)+1)*w^j := by
    calc (setAllowance G α j:ℝ)*(z:ℝ)^j ≤ (Real.exp 1*((j:ℝ)+1)*d^(j+1))*(z:ℝ)^j := mul_le_mul_of_nonneg_right bound (pow_nonneg z.2 _)
         _ = _ := by dsimp only [w]; rw [mul_pow,pow_succ]; ring
  rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
  push_cast
  simpa [add_mul] using add_le_add first (le_refl ((z:ℝ)^j))

#print axioms actual_set_liminf_one_le
#print axioms local_set_allowance_series
#print axioms local_tuple_allowance_series
end KiwiLean.R418
