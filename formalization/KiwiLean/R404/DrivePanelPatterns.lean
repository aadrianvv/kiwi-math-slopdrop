import KiwiLean.R404.DrivePanelPrices

/-! Mixed hit and miss patterns for arbitrarily many overlapping
networks. Each network is a connected finite collection of interior
rectangles containing zero. They read the same critical field. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead


open KiwiLean.R404.GPSRoom.Signals
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
def avoid (k : ℕ) {ι : Type} (P : ι → Rect) : Signal :=
  fun n => (⋃ i, arm k (P i) n)ᶜ

def networks (k : ℕ) : Set Signal :=
  {E | ∃ (m : ℕ) (P : Fin m → Rect), (∀ i, InteriorPort k (P i)) ∧ JoinedPorts P ∧
    (∃ i, 0 ∈ (P i).sites) ∧ avoid k P = E}

theorem arm_measurable (k n : ℕ) (P : Rect) : MeasurableSet (arm k P n) :=
  MeasurableSet.iUnion fun _ => path_ms _ _ _ true _

theorem network_measurable {k : ℕ} {E : Signal} (mem : E ∈ networks k) (n) :
    MeasurableSet (E n) := by
  obtain ⟨m,P,_,_,_,rfl⟩ := mem
  exact (MeasurableSet.iUnion fun i => arm_measurable k n (P i)).compl

theorem network_prices {k : ℕ} (kp : 0 < k) : PositivePrices (networks k) := by
  intro F sub
  by_cases ne : F.Nonempty
  · have ex (i : F) : ∃ (m : ℕ) (P : Fin m → Rect), (∀ j, InteriorPort k (P j)) ∧
        JoinedPorts P ∧ (∃ j, 0 ∈ (P j).sites) ∧ avoid k P = i.val := sub i.val i.property
    choose m P pin joined root eq using ex
    let J := Σ i : F, Fin (m i)
    let T : J → Rect := fun j => P j.1 j.2
    have net : network k T = ⋃ i, network k (P i) := by
      unfold network
      exact iUnion_sigma _
    have mark (i : F) : 0 ∈ network k (P i) := by
      obtain ⟨j,h⟩ := root i
      exact mem_iUnion.mpr ⟨j,window_zero h _⟩
    have conn : IsPreconnected (network k T) := by
      rw [net]
      refine isPreconnected_iUnion ?_ (fun i => network_connected _ (joined i) k)
      exact ⟨0,mem_iInter.mpr mark⟩
    have zero : 0 ∈ network k T := by
      obtain ⟨i,hi⟩ := ne
      rw [net]
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,mark _⟩
    obtain ⟨L,lim⟩ := network_price T kp (fun i => pin _ _) conn zero
    refine ⟨1-L,(lim.const_sub 1).congr ?_⟩
    intro n
    have same : common F n = avoid k T n := by
      ext ω
      rw [avoid,iUnion_sigma]
      simp only [common,mem_ofPred_eq,mem_compl_iff,mem_iUnion,not_exists]
      constructor
      · intro all i
        have good := all i.val i.property
        rw [← eq i] at good
        simpa only [avoid,mem_compl_iff,mem_iUnion,not_exists] using good
      intro all i hi
      have good := all ⟨i,hi⟩
      change ω ∈ (⟨i,hi⟩ : F).val n
      rw [← eq ⟨i,hi⟩]
      simpa only [avoid,mem_compl_iff,mem_iUnion,not_exists] using good
    rw [same,avoid,probReal_compl_eq_one_sub
      (MeasurableSet.iUnion fun i => arm_measurable k n (T i))]
    rfl
  have empty (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [empty]
  exact ⟨_,tendsto_const_nhds⟩

theorem network_patterns {k : ℕ} (kp : 0 < k) {E : ℕ → Signal} (mem : ∀ i, E i ∈ networks k)
    (n : ℕ) (u : Tape) :
    ∃ L, Tendsto (fun j => (siteLaw critical).real (answers E j ⁻¹' word n u)) atTop (𝓝 L) := by
  have eq (m) : common ∅ m = univ := by ext;simp [common]
  simpa only [eq,univ_inter] using signed_prices (network_prices kp) mem
    (fun i => network_measurable (mem i)) n u ∅ (by simp)

#print axioms network_prices
#print axioms network_patterns

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
