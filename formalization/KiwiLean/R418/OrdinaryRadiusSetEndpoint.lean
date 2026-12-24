import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.UnlabelledLimitReduction

/-! The exact §8 original-orbit assembly needs only the quotient's universal decorated
ordinary disk, which direct hereditary omega-partition induction supplies without a
coherent wreath-subgroup recognition theorem. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- §8, ordinary-weight sum majorization and the cellular induction for
an arbitrary equivariant partition into actual exterior types. -/
theorem partition_set_series_of_radii (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j))
    (radii : HasOrdinaryRadii (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz0 : 0<z) (hz : z<1)
    (localSum : Summable (fun j : ℕ=>(K j:ℝ≥0)*z^j)) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let w (t : Tag K) := t.1+1
  have row (j : ℕ) : (∑' t : Fin (K (j+1)),(z:ℝ)^(j+1))=(K (j+1):ℝ)*(z:ℝ)^(j+1) := by
    simp [tsum_fintype,nsmul_eq_mul]
  have sg : Summable (fun j : ℕ=>(K j:ℝ)*(z:ℝ)^j) := by simpa using NNReal.summable_coe.mpr localSum
  have tagSum : Summable (fun t : Tag K=>(z:ℝ)^(w t)) :=
    (summable_sigma_of_nonneg (f:=fun t : Tag K=>(z:ℝ)^w t) (fun _=>pow_nonneg z.2 _)).mpr
      ⟨fun _=>Summable.of_finite,((summable_nat_add_iff 1).mpr sg).congr (fun j=>(row j).symm)⟩
  have S := radii _ w (fun _=>Nat.succ_pos _) (show (0:ℝ)<z from hz0) (show (z:ℝ)<1 from hz) tagSum
  obtain ⟨E,wt⟩ := setOrbit_decoration_embedding G π ρ commute K emb
  let X := (n : ℕ) × SetOrbits G α n
  have sx : Summable (fun o : X=>(z:ℝ)^o.1) :=
    (S.comp_injective E.injective).congr (fun x=>congrArg ((z:ℝ)^·) (wt x))
  have ord := ((summable_sigma_of_nonneg (f:=fun o : X=>(z:ℝ)^o.1) (fun _=>pow_nonneg z.2 _)).mp sx).2
  apply NNReal.summable_coe.mp
  apply ord.congr
  intro n
  let : Finite (SetOrbits G α n) := oligo n
  let : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- The sole implication is for the genuine component quotient, not an assumption
about the original set or tuple sequence. Finite quotients are proved directly. -/
theorem unlabelled_limit_from_quotient_radii [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : let Q := finiteAgreementClosure (componentAction G ℚ).range
      Infinite (GenuineComponents G ℚ) → liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤ → HasOrdinaryRadii Q) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h=>finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have radii : HasOrdinaryRadii Q := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with f|f
    · let := f
      exact (CellularGenerated.finite Q).hasOrdinaryRadii
    · exact classification f (qlow.trans_lt (lt_top_iff_ne_top.mpr finiteL)).ne
  let K (j : ℕ) := setAllowance G α j+1
  have bound (c) (j : ℕ) : Nonempty (ExteriorSetPalette G (cells π c) j↪Fin (K j)) := by
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite c j
    exact ⟨intrinsicPaletteEmbedding col hc⟩
  have result := partition_set_series_of_radii G π ρ (fun _ _=>rfl) setO K (fun c j=>(bound c j).some)
    radii r⁻¹ (inv_pos.mpr (zero_lt_one.trans one)) (inv_lt_one_of_one_lt₀ one) (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using result

#print axioms partition_set_series_of_radii
#print axioms unlabelled_limit_from_quotient_radii
end KiwiLean.R418
