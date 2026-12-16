import KiwiLean.R398.PeelPhysicalScale

/-!
# Local geometry and local probability estimates

All local thresholds use m, the current conformal radius. The mark
selection rule is physical incidence with the tile under the ideal
disk angle. No transition map, angular error, history or block is
part of these data. Cardy accuracy and single-ring blocking are
separate assertions, not consequences of the geometry.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def localError (A β : ℝ) (V : Set Site) := A * radius V ^ (-β)

structure Physical (U : Set Site) (A β L : ℝ) where
  pos : Type
  view : pos → Frame
  maps : ∀ i, Pointed (view i).sites
  first : pos
  sites : (view first).sites = U
  exterior : (view first).white = Uᶜ
  starts : (view first).state = initial
  sound : ∀ i, (view i).Sound U
  domains : ∀ i, Domain (view i).sites
  arc : ∀ i, (maps i).WhiteArc (view i).white (view i).state.angle
  marked : pos → Quad → Quad → Prop
  marks : ∀ i Q R, marked i Q R → Q.sites = (view i).sites ∧ R.sites = (view i).sites
  select : ∀ i, L ≤ radius (view i).sites → (view i).state.angle < 2*π →
    ∃ Q R, marked i Q R ∧ (maps i).Pins Q.offsets Cardy.regular ∧ (maps i).Pins R.offsets skew
  reveal : ∀ i Q R, marked i Q R → PairNear Q R (1/8) → L ≤ radius (view i).sites →
    32*localError A β (view i).sites ≤ 2*π-(view i).state.angle →
    Nonempty (PhysicalStep view maps marked i Q R)

namespace Physical

variable {U : Set Site} {A β L ε p : ℝ} (P : Physical U A β L)

def TileMesh : Prop :=
  ∀ i, L ≤ radius (P.view i).sites → (P.maps i).Mesh (localError A β (P.view i).sites)

def CardyEstimate : Prop :=
  ∀ i Q R, P.marked i Q R → PairNear Q R (1/8) → L ≤ radius (P.view i).sites →
    PairAccurate Q R (localError A β (P.view i).sites)

def RingEstimate (p : ℝ) : Prop :=
  ∀ i, L ≤ radius (P.view i).sites →
    Blocked (P.view i).sites (P.maps i).coord (localError A β (P.view i).sites) (1/100) p

theorem early (S : Scale ε (radius U) A β L) {i : P.pos}
    (h : (P.view i).state.clock ≤ log (radius U)/2 + 1/2) :
    L ≤ radius (P.view i).sites ∧ Small (localError A β (P.view i).sites) (mesh ε/100) :=
  S.early rfl (P.sound i) h

theorem positive (ap : 0 < A) (i : P.pos) : 0 < localError A β (P.view i).sites :=
  mul_pos ap (rpow_pos_of_pos (P.sound i).pos _)

theorem shield (S : Scale ε (radius U) A β L) (diam : P.TileMesh) (rings : P.RingEstimate p)
    (i : P.pos) (early : (P.view i).state.clock < log (radius U)/2)
    (short : 2*π-(P.view i).state.angle ≤ ε) : Shield (P.view i) ε p := by
  obtain ⟨le,tiny⟩ := P.early S (i := i) (by linarith only [early])
  have small : localError A β (P.view i).sites ≤ ε := by
    linarith only [tiny.le,S.fine.thin,S.fine.pos]
  refine ⟨(P.maps i).gauge (P.domains i).1 (P.arc i) (diam i le) small short,?_⟩
  intro r low high
  exact rings i le r (by linarith only [small,low,S.fine.pos]) (high.trans S.top)

theorem choose (S : Scale ε (radius U) A β L) (ap : 0 < A) (diam : P.TileMesh)
    (i : P.pos) (early : (P.view i).state.clock < log (radius U)/2)
    (long : ε < 2*π-(P.view i).state.angle) :
    ∃ Q R, P.marked i Q R ∧ PairNear Q R (1*mesh ε^3) := by
  obtain ⟨le,tiny⟩ := P.early S (i := i) (by linarith only [early])
  obtain ⟨Q,R,m,a,b⟩ := P.select i le (by linarith only [S.fine.pos,long])
  have use {x y : Triple} (h : (P.maps i).Pins x y) (c : Central y) :=
    (P.maps i).pins_near (diam i le) (P.positive ap i) (tiny.le.trans tiny.tiny) h c
  rw [one_mul]
  exact ⟨Q,R,m,(use a regular_central).trans (cubic tiny),(use b skew_central).trans (cubic tiny)⟩

end Physical
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
