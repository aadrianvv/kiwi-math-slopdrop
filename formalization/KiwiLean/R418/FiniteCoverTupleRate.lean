import KiwiLean.R418.FiniteCoverRate
import KiwiLean.R418.CellularLabelled
import KiwiLean.R418.LabelledAssemblyEndpoint
import Mathlib.Analysis.SpecificLimits.Normed

/-! A bounded finite (possibly arbitrarily twisted) cover of a cellular-closure action
has entire factorial-normalized labelled orbit EGF. Together with the ordinary finite-cover
calculation this gives the exact two roots (0,1) without any assumption of cellularity or
oligomorphy on the cover itself, independent of the full structural classification. -/
namespace KiwiLean.R418
open Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β H : Type*}

/-- Finite set-orbit counts already imply finite tuple-orbit counts at the very same rank.
Choose just one set in each orbit; every representative injects into a chosen set. -/
theorem tuple_orbits_finite_of_set_orbits [Group H] [MulAction H α] [DecidableEq α] (n : ℕ)
    [Finite (SetOrbits H α n)] : Finite (TupleOrbits H α n) := by
  classical
  let S := SetOrbits H α n
  let X := (s:S) × (Fin n ↪ ↑(s.out.val))
  let send (p:X) : TupleOrbits H α n := Quotient.mk _ (p.2.trans (Function.Embedding.subtype _))
  apply Finite.of_surjective send
  intro q
  induction q using Quotient.inductionOn with
  | _ v =>
    let A := Set.powersetCard.mulActionHom_of_embedding H α n
    let s : S := Quotient.mk _ (A v)
    obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk _ s.out=Quotient.mk (MulAction.orbitRel H _) (A v) from s.out_eq)
    let u := g • v
    have eu : A u=s.out := (map_smul A g v).trans hg
    have mem (i : Fin n) : u i∈s.out.val := by
      rw [←eu]; change u i∈Set.powersetCard.ofFinEmb n α u
      exact (Set.powersetCard.mem_ofFinEmb_iff_mem_range n α u _).mpr ⟨i,rfl⟩
    let w : Fin n ↪ ↑(s.out.val) := ⟨fun i=>⟨u i,mem i⟩,fun _ _ h=>u.injective (congrArg Subtype.val h)⟩
    refine ⟨⟨s,w⟩,?_⟩
    exact Quotient.sound (show MulAction.orbitRel H _ u v from ⟨g,rfl⟩)

/-- Whole labelled EGF, not just a single-radius estimate. A coordinate tag in a fibre
of size d has d choices; the corresponding local EGF is ≤ exp(d z). The tags are local:
'these identifications need not commute with the action' is built into the assembly theorem. -/
theorem finite_cover_entire_tuple_action [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) : EntireTupleAction G := by
  classical
  let Q := finiteAgreementClosure ρ.range
  have fin (n) : Finite (TupleOrbits G α n) := by
    let := finite_cover_finite_sets G π ρ commute d bounded C n
    exact tuple_orbits_finite_of_set_orbits n
  have qfin (n) : Finite (TupleOrbits ρ.range β n) := by
    change Finite (Quotient (MulAction.orbitRel ρ.range (Fin n ↪ β)))
    rw [←finiteAgreement_tuple_setoid ρ.range n]
    exact (cellular_labelled_entire C).1 n
  have entire (z:ℝ≥0) : Summable (fun k : ℕ=>tupleOrbitSeq ρ.range β k*z^k) :=
    ((cellular_labelled_entire C).2 z).congr (fun k=>by rw [tupleOrbitSeq,tupleOrbitSeq,finiteAgreement_count])
  let u (j : ℕ) := Fintype.card (Fin j→Fin d)
  have palette (c : β) (m : ℕ) : ∃col : PatchTuples {x|π x=c} m → Fin (u m),
      ∀x y,col x=col y → ExteriorTupleTypeEq G {x|π x=c} x.val y.val := by
    let tag (x : PatchTuples {y|π y=c} m) (i : Fin m) := bounded c ⟨x.val i,x.property i⟩
    let e := Fintype.equivFin (Fin m→Fin d)
    refine ⟨fun x=>e (tag x),?_⟩
    intro x y he D _
    refine ⟨1,G.one_mem,fun _ _=>rfl,?_⟩
    intro i
    exact congrArg Subtype.val ((bounded c).injective (congrFun (e.injective he) i))
  refine ⟨fin,?_⟩
  intro z
  apply assembled_labelled_series G π ρ commute fin qfin u palette entire z
  apply NNReal.summable_coe.mp
  simpa only [u,Fintype.card_fun,Fintype.card_fin,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_pow,
    NNReal.coe_natCast,Nat.cast_pow,mul_pow] using Real.summable_pow_div_factorial ((d:ℝ)*z)

/-- Arbitrary bounded finite covers, with genuine sharp limits on both orbit sequences. -/
theorem bounded_cover_both_rates [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  have ent := finite_cover_entire_tuple_action G π ρ commute d bounded C
  refine ⟨fun n=>⟨ent.1 n,finite_cover_finite_sets G π ρ commute d bounded C n⟩,?_,finite_cover_exact_set_rate G π ρ commute d bounded C⟩
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have pos : 0<r.toNNReal := by rw [←ENNReal.coe_pos,ENNReal.coe_toNNReal rt]; exact hr
  have s : Summable (fun n : ℕ=>tupleOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using ent.2 r.toNNReal⁻¹
  filter_upwards [eventually_root_le_of_summable pos s] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms tuple_orbits_finite_of_set_orbits
#print axioms finite_cover_entire_tuple_action
#print axioms bounded_cover_both_rates
end KiwiLean.R418
