import KiwiLean.R404.DriveArcPhysical

/-! Initialize all auxiliary white arcs starting at the chosen
corner of the physical chart. The ordinary full-wiring estimates
continue to hold simultaneously. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Boundary
theorem corner_charts (ι : Type) [Nonempty ι] :
    ∃ A β L p : ℝ, 0 < A ∧ 0 < β ∧ 0 < p ∧ p < 1 ∧
      ∀ U : Set Site, Domain U → ∀ D : Pointed U, ∀ M : ι → Mark D,
        ∃ P : Physical U A β L, P.TileMesh ∧ P.CardyEstimate ∧ P.RingEstimate p ∧
          (P.maps P.first).relative = D.relative ∧
          ∃ T : ∀ i, ι → Mark (P.maps i), Binds P T ∧ (∀ i j, (P.view i).state.angle ≤ (T i j).angle) ∧
            ∀ j, (T P.first j).width = (M j).width ∧ (T P.first j).body = (M j).body := by
  obtain ⟨A,β,L,ap,bp,test⟩ := markedCardy
  obtain ⟨B,γ,M,p,bpos,gp,pp,lt,ring⟩ := ringGap
  let C := max (max A B) tileConstant
  let η := min (min β γ) holder
  have ep : 0 < η := lt_min (lt_min bp gp) holder_pos
  obtain ⟨N,high,small⟩ := Peel.small_error (A := C) ep (max (max L M) 1)
  have one := (le_max_right (max L M) 1).trans high
  have both := (le_max_left (max L M) 1).trans high
  have ac : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have bc : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have eb : η ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have eg : η ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C,η,N,p,ap.trans_le ac,ep,pp,lt,?_⟩
  intro U dom D M
  let J : Pair ι U :=
    ⟨⟨U,Uᶜ,2*π,dom.1,Subset.rfl,dom,D,Painting.initial _ (M (Classical.arbitrary ι)).paint.tip⟩,M,
      fun j => (M j).paint.range.2⟩
  have starts : J.view.state = initial := by simp [J,Pair.view,Scene.view,initial]
  refine ⟨Pair.physical TileDomain.Mapping.domain_charts (le_max_right _ _) (min_le_right _ _) one small
    J rfl rfl starts,?_,?_,?_,rfl,Pair.mark,Pair.binds _ _ _ _ _ J _ _ _,Pair.order,fun _ => ⟨rfl,rfl⟩⟩
  · intro K large
    change Pair ι U at K
    exact K.main.chart_mesh (le_max_right _ _) (min_le_right _ _) (one.trans large)
  · intro K Q R marked near large
    change Pair ι U at K
    change K.main.marked Q R at marked
    change N ≤ radius K.main.sites at large
    obtain ⟨a,b,t,u,rfl,rfl⟩ := marked
    have est := test K.main.sites K.main.dom K.main.chart K.main.paint.tip (((max_le_iff.mp both).1).trans large)
    have cmp := error_mono (one.trans large) ap ac eb
    exact ⟨(est a t (Or.inl near.reg)).trans cmp,(est b u (Or.inr near.sk)).trans cmp⟩
  · intro K large r low high
    change Pair ι U at K
    change N ≤ radius K.main.sites at large
    have cmp := error_mono (one.trans large) bpos bc eg
    exact ring K.main.sites K.main.dom K.main.chart (((max_le_iff.mp both).2).trans large)
      r (cmp.trans low) high

#print axioms corner_charts

end Shadow

end
end KiwiLean.R404.Triangular.Drive
