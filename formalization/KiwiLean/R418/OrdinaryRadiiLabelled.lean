import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.CellularLabelled

/-! Full factorial normalization and the zero labelled rate from genuine weighted ordinary
orbit series, even when the action itself is not assembled from the cellular constructors.
Only finite palettes of unit weight enter this implication. -/
namespace KiwiLean.R418
open Finset Filter
open scoped NNReal ENNReal Topology
variable {α:Type*}
namespace ColourAmplification
private theorem coloured_series {G:Subgroup (Equiv.Perm α)} (C:HasOrdinaryRadii G) (k:ℕ)
    (r:ℝ) (hr:0≤r) (low:r<1) : DecorationGraph.Series G (fun _:Fin k=>1) r := by
  by_cases pos : 0<r
  · exact C (Fin k) (fun _=>1) (fun _=>by decide) pos low Summable.of_finite
  · have eq : r=0 := le_antisymm (le_of_not_gt pos) hr
    subst r
    have H := C (Fin k) (fun _=>1) (fun _=>by decide) (z:=1/2) (by norm_num) (by norm_num) Summable.of_finite
    apply Summable.of_nonneg_of_le (fun _=>pow_nonneg (by norm_num) _) _ H
    intro q
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Finiteness of each true finite-colour rank now needs only the hereditary ordinary radius conclusion. -/
theorem finite_rank_of_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) (k n : ℕ) : Finite (Rank G k n) := by
  have s := coloured_series C k (1/2) (by norm_num) (by norm_num)
  apply Finite.of_summable_const (pow_pos (by norm_num : (0:ℝ)<1/2) n)
  exact (s.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : Rank G k n→_))).congr
    (fun t=>congrArg ((1/2:ℝ)^·) t.property)

theorem rank_series_of_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) (k : ℕ) (r : ℝ)
    (hr : 0≤r) (low : r<1) : Summable (fun n : ℕ=>(Nat.card (Rank G k n):ℝ)*r^n) := by
  classical
  have s := coloured_series C k r hr low
  let ar := DecorationGraph.orbitWt G (fun _ : Fin k=>1)
  let unlink : ((n:ℕ)×Rank G k n) ≃ DecorationGraph.Orbits G (Fin k) := Equiv.sigmaFiberEquiv ar
  have ser : Summable (fun t : (n:ℕ)×Rank G k n=>r^t.1) := (s.comp_injective unlink.injective).congr
    (fun t=>congrArg (r^·) t.2.property)
  have h := ((summable_sigma_of_nonneg (f:=fun t : (n:ℕ)×Rank G k n=>r^t.1) (fun t=>pow_nonneg hr _)).mp ser).2
  apply h.congr
  intro n
  let : Finite (Rank G k n) := finite_rank_of_radii C k n
  let : Fintype (Rank G k n) := Fintype.ofFinite _
  simp [tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- For every radius choose an integer k larger than it, and dominate the actual factorial-
normalized tuple EGF at z by the ordinary k-colour series at z/k. -/
theorem entire_by_ordinary_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) :
    (∀n,Finite (TupleOrbits G α n)) ∧ ∀z:ℝ≥0,Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n) := by
  classical
  let : ∀k n,Finite (Rank G k n) := finite_rank_of_radii C
  have fin (n : ℕ) : Finite (TupleOrbits G α n) := by
    let e := (read_coloured_order G n 1).some
    exact Finite.of_injective (fun t : TupleOrbits G α n=>e (t,fun _=>0)) (fun _ _ h=>congrArg Prod.fst (e.injective h))
  let : ∀n,Finite (TupleOrbits G α n) := fin
  refine ⟨fin,?_⟩
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt (z:ℝ)
  have kp : 0<(k:ℝ) := z.2.trans_lt hk
  let r := (z:ℝ)/k
  have low : r<1 := (div_lt_one kp).mpr hk
  have nonneg : 0≤r := div_nonneg z.2 kp.le
  have s := rank_series_of_radii C k r nonneg low
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) _ s
  intro n
  let e := (read_coloured_order G n k).some
  have B := Nat.card_le_card_of_injective e e.injective
  have natB : Nat.card (TupleOrbits G α n)*k^n ≤ Nat.card (Rank G k n)*n.factorial := by
    simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin] using B
  have bound : (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial := by exact_mod_cast natB
  have fac : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have scale : (z:ℝ)=k*r := by dsimp only [r]; field_simp
  simp only [tupleOrbitSeq,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
  rw [scale,mul_pow,div_mul_eq_mul_div,←mul_assoc]
  apply (div_le_iff₀ fac).mpr
  calc (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n*r^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial*r^n := mul_le_mul_of_nonneg_right bound (pow_nonneg nonneg _)
       _ = _ := by ring

end ColourAmplification

theorem entire_tuple_of_ordinary_radii {G:Subgroup (Equiv.Perm α)} (H:HasOrdinaryRadii G) : EntireTupleAction G :=
  ColourAmplification.entire_by_ordinary_radii H

theorem tuple_root_limit_of_ordinary_radii {G : Subgroup (Equiv.Perm α)} (C : HasOrdinaryRadii G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have pos : 0<r.toNNReal := by rw [←ENNReal.coe_pos,ENNReal.coe_toNNReal rt]; exact hr
  have sum := (entire_tuple_of_ordinary_radii C).2 r.toNNReal⁻¹
  have s : Summable (fun n : ℕ=>tupleOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable pos s] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms entire_tuple_of_ordinary_radii
#print axioms tuple_root_limit_of_ordinary_radii
end KiwiLean.R418
