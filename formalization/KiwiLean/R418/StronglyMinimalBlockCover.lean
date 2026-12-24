import KiwiLean.R418.StronglyMinimalDisintegrated
import KiwiLean.R418.FiniteTranspositionQuotient
import KiwiLean.R418.InvariantQuotientOligomorphy
import KiwiLean.R418.QuotientTrichotomy

/-! A disintegrated strongly minimal action is an actual bounded finite cover of
an almost-symmetric base: after quotienting mutual algebraicity, every transposition
outside a finite exceptional set belongs to the closed induced action. No stationarity,
choice of coherent block lifts or coordinatization of the original action is assumed. -/
namespace KiwiLean.R418
open Finset Filter OmegaShell IntrinsicAlgebraicity
open scoped NNReal ENNReal Topology
namespace StronglyMinimalAction
universe u
variable {α:Type u} [DecidableEq α] (G:Subgroup (Equiv.Perm α))

omit [DecidableEq α] in
theorem singleton_alg_iff (a z:α) : Alg G {a} z ↔ Algebraic G a z := by
  rw [←finite_stabilizer_orbit_iff,←singleton_over]; rfl

/-- The non-algebraic real points in different mutual-algebraicity classes remain
in the unique generic orbit over representatives of all the named *other* classes. -/
theorem interalgebraic_base_generic_transports [Infinite α] (sm:OneGenericOrbit G)
    (span:∀D:Finset α,∀z:α,Alg G D z → Alg G ∅ z ∨ ∃a∈D,Alg G {a} z) :
    let C:=interalgebraicBlocks G; let B:=Quotient C.val; let Q:=finiteAgreementClosure (classAction C).range
    ∃E:Finset B,∀S:Finset B,∀x∉S,x∉E→∀y∉S,y∉E→∃q:Q,(∀v∈S,q.val v=v) ∧ q.val x=y := by
  classical
  let C:=interalgebraicBlocks G
  let B:=Quotient C.val
  let π:=Quotient.mk C.val
  let ρ:=classAction C
  let Q:=finiteAgreementClosure ρ.range
  let A:=(finite_algebraic_closure G sm ∅).toFinset
  let E:=A.image π
  change ∃E:Finset B,∀S:Finset B,∀x∉S,x∉E→∀y∉S,y∉E→∃q:Q,(∀v∈S,q.val v=v) ∧ q.val x=y
  refine ⟨E,?_⟩
  intro S x xs xe y ys ye
  let D:=S.image Quotient.out
  have free (b:B) (bs:b∉S) (be:b∉E) : ¬Alg G D b.out := by
    have no : ¬Alg G ∅ b.out := by
      intro h; exact be (b.out_eq ▸ mem_image_of_mem π ((finite_algebraic_closure G sm ∅).mem_toFinset.mpr h))
    intro alg
    rcases span D b.out alg with h|⟨a,ha,dep⟩
    · exact no h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    have rev : Alg G {b.out} c.out := by
      simpa only [Finset.insert_empty] using alg_exchange G sm ∅ c.out b.out no (by simpa only [Finset.insert_empty] using dep)
    have eq : c=b := c.out_eq.symm.trans ((Quotient.sound (show C.val.r c.out b.out from
      ⟨(singleton_alg_iff G _ _).mp dep,(singleton_alg_iff G _ _).mp rev⟩)).trans b.out_eq)
    exact bs (eq ▸ hc)
  obtain ⟨g,fg,move⟩ := generic_pair_match G sm (free x xs xe) (free y ys ye)
  let q:Q:=⟨ρ g,le_finiteAgreementClosure _ ⟨g,rfl⟩⟩
  have send (b:B): q.val b=π (g.val b.out) := congrArg q.val b.out_eq.symm
  exact ⟨q,fun b hb=>(send b).trans ((congrArg π (fg _ (mem_image_of_mem Quotient.out hb))).trans b.out_eq),
    (send x).trans ((congrArg π move).trans y.out_eq)⟩

omit [DecidableEq α] in
/-- On any countable domain, fixing finitely many exceptions and leaving everything
else free is a genuine cellular index action. The exceptions need not be G-invariant. -/
theorem cellular_of_cofinite_transports [Countable α] (closed:finiteAgreementClosure G=G) (E:Finset α)
    (gen:∀S:Finset α,∀x∉S,x∉E→∀y∉S,y∉E→∃q:G,(∀v∈S,q.val v=v) ∧ q.val x=y) : CellularGenerated G := by
  classical
  let tag (x:α) : Option E := if ex:x∈E then some ⟨x,ex⟩ else none
  apply IntrinsicTranspositions.finite_full_block_group_generated tag G
  intro p same
  apply (show finiteAgreementClosure G≤G from closed.le)
  intro S
  let D:=Setoid.ker tag
  have steps {x y:α} (eq:D.r x y) : Equiv.swap x y∈G := by
    change tag x=tag y at eq
    by_cases ex:x∈E
    · by_cases ey:y∈E
      · have val : (⟨x,ex⟩:E)=⟨y,ey⟩ := by simpa only [tag,dite_eq_left ex,dite_eq_left ey,Option.some.injEq] using eq
        obtain rfl:=congrArg Subtype.val val; rw [Equiv.swap_self]; exact G.one_mem
      · simp only [tag,dite_eq_left ex,dite_eq_right ey] at eq; contradiction
    · by_cases ey:y∈E
      · simp only [tag,dite_eq_right ex,dite_eq_left ey] at eq; contradiction
      · exact point_swap_of_generic_transports G closed E gen ex ey
  obtain ⟨q,_,h⟩:=IntrinsicTranspositions.interpolate G D (fun {_ _} k=>steps k) p same S
  exact ⟨q.val,q.property,h⟩

/-- Countable structural theorem: disintegrated finite real closures suffice for both
sharp original rates, without an external classification of any kind. -/
theorem countable_disintegrated_both_rates [Countable α] [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (span:∀D:Finset α,∀z:α,Alg G D z → Alg G ∅ z ∨ ∃a∈D,Alg G {a} z) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  classical
  let C:=interalgebraicBlocks G
  let π:=Quotient.mk C.val
  let ρ:=classAction C
  let Q:=finiteAgreementClosure ρ.range
  obtain ⟨E,gen⟩:=interalgebraic_base_generic_transports G sm span
  have cellular:CellularGenerated Q:=cellular_of_cofinite_transports Q (finiteAgreementClosure_idempotent _) E gen
  obtain ⟨S,cover⟩:=actual_quotient_representatives C oligo
  obtain ⟨d,hd⟩:=uniform_finite_fibres_of_representatives G π ρ (fun _ _=>rfl) ⟨S,cover⟩ (finite_interalgebraic_classes G oligo)
  exact (bounded_cover_both_rates G π ρ (fun _ _=>rfl) d (fun c=>(hd c).some) cellular).2

#print axioms interalgebraic_base_generic_transports
#print axioms cellular_of_cofinite_transports
#print axioms countable_disintegrated_both_rates
end StronglyMinimalAction
end KiwiLean.R418
