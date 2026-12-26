import KiwiLean.R404.DriveArcPrices

/-! As another choice of painted arc, wire the entire exterior.
This removes the origin constraint for genuine four-wall panels. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace Observer

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom.Signals
variable {ι : Type} [Fintype ι] (ports : ι → Rect)

def full (n : ℕ) := (sites n)ᶜ

theorem full_future (n : ℕ) (ω : Config) :
    future (sites n) (full n) ω = KiwiLean.R398.Arm.wired (sites n) ω := by
  have eq : (openSites ω ∩ sites n) ∪ full n = openSites ω ∪ (sites n)ᶜ := by
    rw [full,inter_union_distrib_right,union_compl_self,inter_univ]
  rw [future,eq]
  rfl

theorem full_hit (K : Set ℂ) (n : ℕ) : ArcRead.hit full K n = Rhombus.hit K n := by
  simp only [ArcRead.hit,Rhombus.hit,full_future]

theorem full_price (kp : 0 < k) (pin : ∀ i, InteriorPort k (ports i))
    (conn : IsPreconnected (network k ports)) :
    ∃ L, Tendsto (fun n => Exact.mass (⋃ i, arm k (ports i) n)) atTop (𝓝 L) := by
  rcases isEmpty_or_nonempty ι with empty|ne
  · simp only [iUnion_of_empty]
    exact ⟨_,tendsto_const_nhds⟩
  obtain ⟨_,good⟩ := ArcRead.network_target ports (Classical.choice ne) kp pin conn
  have s := ArcRead.admissible (k:=1) (a:=-1) (b:=1) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨D,_,_,_,eq,dir,_,paint⟩ := ArcRead.west_any s.height (s.near.mono fun _ h => h.1)
  have init : ∀ᶠ n in atTop, Painting (D n) (full n) (2*π) :=
    paint.mono fun _ p => Painting.initial _ p.tip
  have robust : ArcRead.Robust full (network k ports) (fun n => k*n) := by
    unfold ArcRead.Robust
    simp only [ArcRead.near,full_hit,full_future]
    exact network_regular ports kp pin
  obtain ⟨L,hL⟩ := good.price eq dir (tendsto_const_nhds (x:=2*π)) init robust
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [full_hit,network_hit]
  exact congrArg Exact.mass (iUnion_congr fun i => (pin i).hit_eq kp np)

theorem rim_prices (kp : 0 < k) (pin : ∀ i, InteriorPort k (ports i))
    (sg : ∀ i, Exact.Segment (ports i)) (joined : JoinedPorts ports) :
    (∀ E ∈ panel k ports, E ∈ segments) ∧ ∃ L, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, (siteLaw critical).real (common (panel k ports) j)) / n)
        atTop (𝓝 L) := by
  constructor
  · intro E mem
    obtain ⟨⟨i,s⟩,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨_,_,_,false,by unfold Proper board;dsimp;constructor <;> omega,
      (pin i).inside,wall_inside _ _,sg i,wall_segment kp s,(pin i).separate s,rfl⟩
  obtain ⟨L,lim⟩ := full_price ports kp pin (network_connected _ joined k)
  have raw : Tendsto (fun n => Exact.mass (common (panel k ports) n)) atTop (𝓝 (1-L)) :=
    (lim.const_sub 1).congr fun n => (panel_price ports k n).symm
  exact ⟨_,raw.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms rim_prices

end Observer

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
