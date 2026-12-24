import KiwiLean.R418.CellularDecorationSeries
import KiwiLean.R418.SetOrbitDecorationEmbedding
import KiwiLean.R418.NormalizedOrbitBounds

/-! The full discrete and analytic assembly of the ordinary set series
on an actual equivariant partition with finite exterior palettes. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- §8, ordinary-weight sum majorization and the cellular induction for
an arbitrary equivariant partition into actual exterior types. -/
theorem partition_set_series_of_cellular (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j))
    (classed : CellularGenerated (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz : z<1)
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
  have S := DecorationGraph.cellular_series classed w (fun _=>Nat.succ_pos _) z.2 (show (z:ℝ)<1 from hz) tagSum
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

#print axioms partition_set_series_of_cellular
end KiwiLean.R418
