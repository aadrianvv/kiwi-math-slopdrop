import KiwiLean.R404.DriveArcPatterns

/-! Joint positive prices for actual open-path segment tests.
Each interior segment passes through a common lattice site. Their shared western
terminal can be any nondegenerate integer segment on that side. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom.Signals

def reverseEvent (E : Signal) : Signal := fun n => (E n)ᶜ

theorem complemented {S : Set Signal} (p : PositivePrices S)
    (me : ∀ E ∈ S, ∀ n, MeasurableSet (E n)) :
    PositivePrices {E | reverseEvent E ∈ S} := by
  intro F sub
  suffices claim : ∀ G : Finset Signal, (∀ A ∈ G, A ∈ S) →
      ∃ L, Tendsto (fun n => Exact.mass (common F n ∩ common G n)) atTop (𝓝 L) by
    have eq (n) : common ∅ n = univ := by ext;simp [common]
    simpa only [eq,inter_univ,Exact.mass] using claim ∅ (by simp)
  induction F using Finset.induction_on with
  | empty =>
    intro G ok
    have eq (n) : common ∅ n = univ := by ext;simp [common]
    simpa only [eq,univ_inter,Exact.mass] using p G ok
  | @insert E F _ ih =>
    intro G ok
    have mem : reverseEvent E ∈ S := sub E (Finset.mem_insert_self _ _)
    have old := ih (fun A h => sub A (Finset.mem_insert_of_mem h))
    obtain ⟨L,lim⟩ := old G ok
    obtain ⟨M,along⟩ := old (insert (reverseEvent E) G)
      (by
          intro A h
          rcases Finset.mem_insert.mp h with rfl|a
          · exact mem
          exact ok A a)
    refine ⟨L-M,(lim.sub along).congr ?_⟩
    intro n
    let W := common F n ∩ common G n
    have hit : common F n ∩ common (insert (reverseEvent E) G) n = W ∩ reverseEvent E n := by
      ext ω
      simp only [W,common,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    have miss : common (insert E F) n ∩ common G n = W \ reverseEvent E n := by
      ext ω
      simp only [W,common,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert,
        Set.mem_sdiff,reverseEvent,mem_compl_iff]
      tauto
    rw [hit,miss]
    exact sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ:=siteLaw critical)
      (s:=W) (me _ mem n)).symm

def rooted (k : ℕ) (a b : ℤ) (x : Site) : Set Signal :=
  {E | ∃ P : Rect, InteriorPort k P ∧ Exact.Segment P ∧ x ∈ P.sites ∧
    event (board k) P (side k a b) true = E}

theorem open_prices (x : Site) (kp : 0 < k) (low : -(k:ℤ) ≤ a) (ord : a < b) (high : b ≤ k) :
    rooted k a b x ⊆ segments ∧ PositivePrices (rooted k a b x) := by
  have s := admissible kp low ord high
  constructor
  · rintro _ ⟨T,port,sg,_,rfl⟩
    exact ⟨_,_,_,true,by unfold Proper board;dsimp;constructor <;> omega,
      port.inside,s.inside,sg,s.segment,s.sep port,rfl⟩
  intro F sub
  apply complemented (network_prices (x:=x) s (prices 2)) (fun _ m => measurable m) F
  intro E mem
  obtain ⟨T,port,_,mark,rfl⟩ := sub E mem
  refine ⟨1,fun _ => T,fun _ => port,?_,⟨0,mark⟩,?_⟩
  · exact fun i j => Relation.ReflTransGen.single ⟨x,mark,mark⟩
  funext n
  simp only [avoid,contacts,reverseEvent,iUnion_const]

#print axioms open_prices

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
