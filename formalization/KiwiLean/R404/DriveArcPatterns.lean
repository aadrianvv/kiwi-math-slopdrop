import KiwiLean.R404.DriveArcPrices

/-! Mixed hit and miss patterns against a single selected boundary
segment. The networks share an arbitrary interior lattice site.
The terminal segment and the underlying site coloring are shared. -/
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

def avoid (k : ℕ) (a b : ℤ) {ι : Type} (ports : ι → Rect) : Signal :=
  fun n => (contacts k a b ports n)ᶜ

def networks (k : ℕ) (a b : ℤ) (x : Site) : Set Signal :=
  {E | ∃ (m : ℕ) (P : Fin m → Rect), (∀ i, InteriorPort k (P i)) ∧ JoinedPorts P ∧
    (∃ i, x ∈ (P i).sites) ∧ avoid k a b P = E}

variable {x : Site}

theorem measurable {E : Signal} (mem : E ∈ networks k a b x) (n) :
    MeasurableSet (E n) := by
  obtain ⟨m,T,_,_,_,rfl⟩ := mem
  have me : MeasurableSet (contacts k a b T n) := MeasurableSet.iUnion fun _ => path_ms _ _ _ true _
  exact me.compl

theorem network_prices {δ : ℝ} (s : Wide δ k a b) (est : Priced δ) :
    PositivePrices (networks k a b x) := by
  intro F sub
  by_cases ne : F.Nonempty
  · have ex (i : F) : ∃ (m : ℕ) (P : Fin m → Rect), (∀ j, InteriorPort k (P j)) ∧
        JoinedPorts P ∧ (∃ j, x ∈ (P j).sites) ∧ avoid k a b P = i.val := sub i.val i.property
    choose m ports pin joined root eq using ex
    let J := Σ i : F, Fin (m i)
    let T : J → Rect := fun j => ports j.1 j.2
    have net : network k T = ⋃ i, network k (ports i) := by
      unfold network
      exact iUnion_sigma _
    have mark (i : F) : Observer.anchor k x ∈ network k (ports i) := by
      obtain ⟨j,h⟩ := root i
      exact mem_iUnion.mpr ⟨j,window_mem h _⟩
    have conn : IsPreconnected (network k T) := by
      rw [net]
      refine isPreconnected_iUnion ?_ (fun i => network_connected _ (joined i) k)
      exact ⟨_,mem_iInter.mpr mark⟩
    obtain ⟨L,lim⟩ := est s T (fun i => pin _ _) conn
    refine ⟨1-L,(lim.const_sub 1).congr ?_⟩
    intro n
    have same : common F n = avoid k a b T n := by
      ext ω
      rw [avoid,contacts,iUnion_sigma]
      simp only [common,mem_ofPred_eq,mem_compl_iff,mem_iUnion,not_exists]
      constructor
      · intro all i
        have good := all i.val i.property
        rw [← eq i] at good
        simpa only [avoid,contacts,mem_compl_iff,mem_iUnion,not_exists] using good
      intro all i hi
      have good := all ⟨i,hi⟩
      change ω ∈ (⟨i,hi⟩ : F).val n
      rw [← eq ⟨i,hi⟩]
      simpa only [avoid,contacts,mem_compl_iff,mem_iUnion,not_exists] using good
    have me : MeasurableSet (contacts k a b T n) :=
      MeasurableSet.iUnion fun _ => path_ms _ _ _ true _
    rw [same,avoid,probReal_compl_eq_one_sub me]
    rfl
  have empty (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [empty]
  exact ⟨_,tendsto_const_nhds⟩

theorem patterns (kp : 0 < k) (low : -(k:ℤ) ≤ a) (ord : a < b) (high : b ≤ k) :
    ∀ E : ℕ → Signal, (∀ i, E i ∈ networks k a b x) →
    ∀ n : ℕ, ∀ u : Tape,
    ∃ L, Tendsto (fun j => (siteLaw critical).real (answers E j ⁻¹' word n u)) atTop (𝓝 L) := by
  have s := admissible kp low ord high
  intro E mem n u
  have eq (m) : common ∅ m = univ := by ext;simp [common]
  simpa only [eq,univ_inter] using signed_prices (network_prices s (prices 2)) mem
    (fun i => measurable (mem i)) n u ∅ (by simp)

#print axioms patterns

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
