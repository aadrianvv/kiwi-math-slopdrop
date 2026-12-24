import KiwiLean.R418.FiniteSpectralBudget
import KiwiLean.R418.SupportedDecorationPalette
import KiwiLean.R418.InflatedOrbitTransport
import KiwiLean.R418.OrdinaryRadii

/-! Weighted orbit summability across a genuine relative partition. The quotient may
permute isomorphic blocks with arbitrary twisting. The only required local groups are
the actual groups supported on one block, and their spectra need not be uniformly given
in advance: finitely many block orbits suffice. -/
namespace KiwiLean.R418
universe u
open Finset MulAction OccupiedSetPattern WeightedGraphInflation
variable {α β T κ : Type*}

/-- No coordinated choices of representatives, coherent lifts of Sym, local palette
cardinalities, or global orbit counts are assumed here. -/
theorem relative_decoration_series [Finite κ] (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (quotient : HasOrdinaryRadii (finiteAgreementClosure ρ.range))
    (centre : κ→β) (cover : ∀c,∃ i : κ,∃g:G,ρ g c=centre i)
    (w : T→ℕ) (pos : ∀t,0<w t) {z : ℝ} (hz : 0<z) (hz1 : z<1)
    (localSeries : ∀i,DecorationGraph.Series (supportedGroup G (cells π (centre i))) w z) :
    DecorationGraph.Series G w z := by
  classical
  let P := family G w π
  let ρ' := indexAction G w ρ
  let H (i:κ) := supportedGroup G (cells π (centre i))
  let D (i:κ) := DecorationGraph.Orbits (H i) T
  let d (i:κ) := DecorationGraph.orbitWt (H i) w
  obtain ⟨K,atCentre,wtag⟩ := finite_spectral_budget D d hz localSeries
  have Kbound (c:β) (n:ℕ) : Nonempty (P.Palette (cells (fun p : Space α w=>π p.1) c) n ↪Fin (K n)) := by
    obtain ⟨i,g,hit⟩ := cover c
    have e : ρ' (liftEquiv G w g) c=centre i := by
      simpa only [ρ',indexAction,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using hit
    let a := admissible_block_embedding P ρ' (index_commutes G w π ρ commute) (liftEquiv G w g) e n
    let b := (local_palette_embedding G π w pos (centre i) n).some
    exact ⟨a.trans (b.trans (atCentre i n).some)⟩
  obtain ⟨F,fw⟩ := inflate_orbits G π w pos
  obtain ⟨E,ew⟩ := P.actual_embedding ρ' (index_commutes G w π ρ commute) K (fun c n=>(Kbound c n).some)
  have big : DecorationGraph.Series (finiteAgreementClosure ρ'.range) (fun t : Tag K=>t.1+1) z := by
    change DecorationGraph.Series (finiteAgreementClosure (indexAction G w ρ).range) _ _
    rw [index_range]; exact quotient _ _ (fun _=>Nat.succ_pos _) hz hz1 wtag
  exact (big.comp_injective (F.trans E).injective).congr (fun q=>congrArg (z^·) ((ew (F q)).trans (fw q)))

/-- Finite-height genuine relative partitions. In particular a Lachlan ω-partition
is allowed here once the index action is identified from its separate symmetric
shells; the independently supported actions are taken literally in the original group. -/
inductive OmegaPartitionedAction : {α : Type u} → Subgroup (Equiv.Perm α) → Prop
  | finite {α : Type u} [Finite α] (G : Subgroup (Equiv.Perm α)) : OmegaPartitionedAction G
  | step {α β : Type u} {κ : Type u} [Finite κ] {G : Subgroup (Equiv.Perm α)}
      (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
      (quotient : CellularGenerated (finiteAgreementClosure ρ.range))
      (centre : κ→β) (cover : ∀c,∃i : κ,∃g:G,ρ g c=centre i)
      (localActions : ∀i,OmegaPartitionedAction (supportedGroup G (cells π (centre i)))) : OmegaPartitionedAction G

/-- The convergence property inducts directly over finite-height ω-partitions even
when the original action has no specified splitting of its block permutations. -/
theorem OmegaPartitionedAction.hasOrdinaryRadii {G : Subgroup (Equiv.Perm α)} (S : OmegaPartitionedAction G) : HasOrdinaryRadii G := by
  induction S with
  | finite G => exact fun _ w _ _ hz _ sums=>DecorationGraph.finite_series G w hz.le sums
  | step π ρ commute quotient centre cover _ ih =>
    intro T w pos z hz hz1 seed
    exact relative_decoration_series _ π ρ commute quotient.hasOrdinaryRadii centre cover w pos hz hz1 (fun i=>ih i T w pos hz hz1 seed)

#print axioms relative_decoration_series
#print axioms OmegaPartitionedAction.hasOrdinaryRadii
end KiwiLean.R418
