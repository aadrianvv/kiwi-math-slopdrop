import KiwiLean.R404.DriveArcAll
import KiwiLean.R404.DriveArcBudget
import KiwiLean.R404.DriveRootRegular

/-! Actual segment panels with one selected side. The two endpoints
may be chosen anywhere along the west side. The interior network
may be anywhere in the board and reads a single critical field. -/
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
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

def contacts (k : ℕ) (a b : ℤ) {ι : Type} (ports : ι → Rect) (n : ℕ) :=
  ⋃ i, event (board k) (ports i) (side k a b) true n

def Priced (δ : ℝ) :=
  ∀ {k : ℕ} {a b : ℤ}, Wide δ k a b → ∀ {ι : Type} [Fintype ι] (ports : ι → Rect),
    (∀ i, InteriorPort k (ports i)) → IsPreconnected (network k ports) →
    ∃ L, Tendsto (fun n => Exact.mass (contacts k a b ports n)) atTop (𝓝 L)

theorem admissible (kp : 0 < k) (low : -(k:ℤ) ≤ a) (ord : a < b) (high : b ≤ k) :
    Wide 2 k a b := by
  have l : -(k:ℝ) < b := by exact_mod_cast low.trans_lt ord
  have r : (a:ℝ) < k := by exact_mod_cast ord.trans_le high
  exact ⟨kp,low,ord,high,by linarith,by linarith⟩

theorem network_target {ι : Type} [Fintype ι] (ports : ι → Rect) (j : ι)
    (kp : 0 < k) (pin : ∀ i, InteriorPort k (ports i)) (conn : IsPreconnected (network k ports)) :
    ∃ c : Site, Observer.Target k c (network k ports) := by
  let c : Site := ((ports j).xlo,(ports j).ylo)
  have m : c ∈ (ports j).sites := ⟨le_rfl,(pin j).active.1,le_rfl,(pin j).active.2⟩
  exact ⟨c,⟨Observer.inside kp (pin j) m,isCompact_iUnion (fun _ => window_compact _ _),
      conn,mem_iUnion.mpr ⟨j,window_mem m k⟩,iUnion_subset fun i => (pin i).sub kp⟩⟩

theorem prices (δ : ℝ) : Priced δ := by
  intro k a b s ι _ ports pin conn
  rcases isEmpty_or_nonempty ι with empty|ne
  · have eq (n) : contacts k a b ports n = ∅ := by simp [contacts]
    simp only [eq]
    exact ⟨_,tendsto_const_nhds⟩
  obtain ⟨_,good⟩ := network_target ports (Classical.choice ne) s.kp pin conn
  obtain ⟨D,x,u,w,eq,dir,lim,paint⟩ := west_any s.height (s.near.mono fun _ h => h.1)
  obtain ⟨L,hL⟩ := good.price eq dir lim paint (robust ports s pin)
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),good.toInside.scale.eventually s.near] with n np run
  rw [network_hit]
  exact congrArg Exact.mass (iUnion_congr fun i => hit_eq s (pin i) run.1 np)

variable {ι : Type} [Fintype ι] (ports : ι → Rect)

def panel (k : ℕ) (a b : ℤ) (ports : ι → Rect) : Finset Signal :=
  Finset.univ.image fun i => event (board k) (ports i) (side k a b) false

theorem panel_price (k n : ℕ) (a b : ℤ) :
    Exact.mass (common (panel k a b ports) n) = 1 - Exact.mass (contacts k a b ports n) := by
  have law : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  have me : MeasurableSet (contacts k a b ports n) :=
    MeasurableSet.iUnion fun _ => path_ms _ _ _ true _
  have eq : common (panel k a b ports) n = flipColors ⁻¹' (contacts k a b ports n)ᶜ := by
    ext ω
    simp only [common,panel,Set.mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
    simp [contacts,event,signed,openPath,flipColors]
  unfold Exact.mass
  rw [eq,law.measureReal_preimage me.compl.nullMeasurableSet,probReal_compl_eq_one_sub me]

theorem segment_prices (kp : 0 < k) (low : -(k:ℤ) ≤ a) (ord : a < b) (high : b ≤ k) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Rect),
    (∀ i, InteriorPort k (P i)) → (∀ i, Exact.Segment (P i)) →
    JoinedPorts P →
    (∀ E ∈ panel k a b P, E ∈ segments) ∧ ∃ L, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, (siteLaw critical).real (common (panel k a b P) j)) / n)
        atTop (𝓝 L) := by
  have s := admissible kp low ord high
  intro ι _ P pin sg joined
  constructor
  · intro E mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    have := s.kp
    exact ⟨_,_,_,false,by unfold Proper board;dsimp;constructor <;> omega,
      (pin i).inside,s.inside,sg i,s.segment,s.sep (pin i),rfl⟩
  obtain ⟨L,lim⟩ := prices 2 s P pin (network_connected _ joined k)
  have raw : Tendsto (fun n => Exact.mass (common (panel k a b P) n)) atTop (𝓝 (1-L)) :=
    (lim.const_sub 1).congr fun n => (panel_price P k n a b).symm
  exact ⟨_,raw.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms prices
#print axioms segment_prices

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
