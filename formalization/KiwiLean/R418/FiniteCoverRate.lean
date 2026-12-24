import KiwiLean.R418.UnlabelledAssemblyEndpoint
import KiwiLean.R418.OrbitAllowances
import Mathlib.Data.Fintype.Powerset

/-! Sharp unlabelled growth on bounded finite covers of cellular quotients.
The original action itself is not assumed cellular. The finite fibre identifications
are arbitrary, not compatible with any group element or with each other. -/
namespace KiwiLean.R418
open Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*}

private noncomputable def subsetTag {G : Subgroup (Equiv.Perm α)} {C : Set α} {d : ℕ}
    (e : C ↪ Fin d) (j : ℕ) : ExteriorSetPalette G C j ↪ Set (Fin d) := by
  let S (v : LocalSets C j) := {a : C|a.val∈v.val.val}
  let key (v : ExteriorSetPalette G C j) : Set (Fin d) := e '' (S v.out)
  refine ⟨key,?_⟩
  intro a b h
  have H := (Set.image_injective.mpr e.injective) (show e '' (S a.out)=e '' (S b.out) from h)
  have changeSet (v w : LocalSets C j) (eq : S v=S w) : v=w := by
    apply Subtype.ext; apply Subtype.ext
    ext x; constructor
    · intro hx; have yes : (⟨x,v.property x hx⟩ : C)∈S v := hx
      exact (Set.ext_iff.mp eq _).mp yes
    · intro hx; have yes : (⟨x,w.property x hx⟩ : C)∈S w := hx
      exact (Set.ext_iff.mp eq _).mpr yes
  exact a.out_eq.symm.trans ((congrArg (Quotient.mk _) (changeSet _ _ H)).trans b.out_eq)

/-- Oligomorphy on finite sets is inherited by the cover, not an extra premise.
One positive-radius sum (z=1/2) controls all homogeneous levels of the true orbit embedding. -/
theorem finite_cover_finite_sets [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d) (C : CellularGenerated (finiteAgreementClosure ρ.range)) (n : ℕ) :
    Finite (SetOrbits G α n) := by
  classical
  let k := Fintype.card (Set (Fin d))
  let K := fun _ : ℕ=>k
  let w (t : Tag K) := t.1+1
  let z : ℝ := 1/2
  have pos : 0<z := by norm_num [z]
  have small : z<1 := by norm_num [z]
  have gt := summable_geometric_of_lt_one pos.le small
  have sg : Summable (fun j : ℕ=>(k:ℝ)*z^(j+1)) := ((summable_nat_add_iff 1).mpr gt).mul_left _
  have tagged : Summable (fun t : Tag K=>z^(w t)) :=
    (summable_sigma_of_nonneg (f:=fun t : Tag K=>z^(w t)) (fun _=>pow_nonneg pos.le _)).mpr
      ⟨fun _=>Summable.of_finite,sg.congr (fun j=>by simp [w,K,tsum_fintype,nsmul_eq_mul])⟩
  have S := DecorationGraph.cellular_series C w (fun _=>Nat.succ_pos _) pos.le small tagged
  obtain ⟨E,wt⟩ := setOrbit_decoration_embedding G π ρ commute K
    (fun c j=>(subsetTag (G:=G) (bounded c) j).trans (Fintype.equivFin (Set (Fin d))).toEmbedding)
  let send (a : SetOrbits G α n) := E ⟨n,a⟩
  have inj : Function.Injective send := E.injective.comp (sigma_mk_injective (β:=fun j=>SetOrbits G α j) (i:=n))
  apply Finite.of_summable_const (pow_pos pos n)
  exact (S.comp_injective inj).congr (fun a=>congrArg (z^·) (wt ⟨n,a⟩))

/-- Unlabelled coefficients of the cover itself converge at every radius below one,
even with arbitrary twists between fibres and no independent local deck actions. -/
theorem finite_cover_set_series [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz : z<1) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let k := Fintype.card (Set (Fin d))
  apply partition_set_series_of_cellular G π ρ commute (finite_cover_finite_sets G π ρ commute d bounded C) (fun _=>k)
    (fun c j=>(subsetTag (G:=G) (bounded c) j).trans (Fintype.equivFin (Set (Fin d))).toEmbedding) C z hz
  apply NNReal.summable_coe.mp
  simpa using (summable_geometric_of_lt_one z.2 (show (z:ℝ)<1 from hz)).mul_left (k:ℝ)

/-- Sharp root exactly one for every infinite bounded finite cover of a
structurally cellular quotient, including non-labelled and twisted covers. -/
theorem finite_cover_exact_set_rate [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  refine tendsto_of_le_liminf_of_limsup_le (actual_set_liminf_one_le G (finite_cover_finite_sets G π ρ commute d bounded C)) ((limsup_le_iff).mpr ?_)
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have hrT : r≠⊤ := (hb'.trans_le le_top).ne
  have h : (1:ℝ≥0)<r.toNNReal := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hrT]
  have sum := finite_cover_set_series G π ρ commute d bounded C r.toNNReal⁻¹ (inv_lt_one_of_one_lt₀ h)
  have S : Summable (fun n : ℕ=>setOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable (zero_lt_one.trans h) S] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal hrT])

#print axioms finite_cover_finite_sets
#print axioms finite_cover_set_series
#print axioms finite_cover_exact_set_rate
end KiwiLean.R418
