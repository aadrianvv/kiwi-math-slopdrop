import KiwiLean.R398.PeelArcOrder

/-!
# One-tile geometry suffices for the block dynamics

Each tile uses a holomorphic transition ratio, retained boundary
equalities and an order rule for the swallowed mark. No Herglotz
integral, sign inequality for a reset, moments or history labels
occur in these inputs. Quantitative Cardy and a fixed layer gap
remain separate probabilistic requirements.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure TileStep {ι : Type} (X : ι → Frame) (marked : ι → Quad → Quad → Prop)
    (i : ι) (Q R : Quad) (u : ℝ) where
  site : Site
  legal : available (X i).sites (X i).white site
  next : Bool → ι
  first : Bool → Quad
  second : Bool → Quad
  sites : ∀ c, (X (next c)).sites = keep (X i).sites site
  white : ∀ c, (X (next c)).white = advance (X i).white site c
  revealQ : ∀ c, Reveal Q (first c) site c
  revealR : ∀ c, Reveal R (second c) site c
  valid : ∀ c, marked (next c) (first c) (second c)
  change : ∀ c, Transition u (dt (X i).state (X (next c)).state)
  other : ∀ c, (change c).Other (X i).state.angle ((X (next c)).state.angle - (change c).tip)
  reg : ∀ c k, (change c).Forward (Q.offsets k) ((first c).offsets k + (change c).tip)
  sk : ∀ c k, (change c).Forward (R.offsets k) ((second c).offsets k + (change c).tip)

def TileStep.turn {ι : Type} {X : ι → Frame} {marked : ι → Quad → Quad → Prop}
    {i : ι} {Q R : Quad} {u : ℝ} (s : TileStep X marked i Q R u) (tiny : u ≤ 1/100) :
    Turn X marked i Q R u where
  site := s.site
  legal := s.legal
  next := s.next
  first := s.first
  second := s.second
  sites := s.sites
  white := s.white
  revealQ := s.revealQ
  revealR := s.revealR
  valid := s.valid
  arc c := (s.change c).arc
  other c := (s.change c).other tiny (s.other c)
  reg c k := (s.change c).forwards tiny (s.reg c k)
  sk c k := (s.change c).forwards tiny (s.sk c k)

structure Atlas (U : Set Site) (ε C p : ℝ) where
  pos : Type
  view : pos → Frame
  first : pos
  sites : (view first).sites = U
  exterior : (view first).white = Uᶜ
  starts : (view first).state = initial
  sound : ∀ i, (view i).Sound U
  marked : pos → Quad → Quad → Prop
  marks : ∀ i Q R, marked i Q R → Q.sites = (view i).sites ∧ R.sites = (view i).sites
  select : ∀ i, (view i).state.clock < log (radius U)/2 →
    ε < 2*π-(view i).state.angle → ∃ Q R, marked i Q R ∧ PairNear Q R (C*mesh ε^3)
  reveal : ∀ i Q R, marked i Q R → PairNear Q R (1/8) →
    (view i).state.clock ≤ log (radius U)/2 + 1/2 →
    ε/2 ≤ 2*π-(view i).state.angle → Nonempty (TileStep view marked i Q R (mesh ε))
  cardy : ∀ i Q R, marked i Q R → PairNear Q R (1/8) →
    (view i).state.clock ≤ log (radius U)/2 + 1/2 → PairAccurate Q R (C*mesh ε^3)
  shortArc : ∀ i, (view i).state.clock < log (radius U)/2 →
    2*π-(view i).state.angle ≤ ε → Shield (view i) ε p

def Atlas.arena {U : Set Site} {ε C p : ℝ} (B : Atlas U ε C p) (tiny : mesh ε ≤ 1/100) :
    Arena U ε C p where
  pos := B.pos
  view := B.view
  first := B.first
  sites := B.sites
  exterior := B.exterior
  starts := B.starts
  sound := B.sound
  marked := B.marked
  marks := B.marks
  select := B.select
  reveal i Q R marked near early gap :=
    (B.reveal i Q R marked near early gap).map fun s => s.turn tiny
  cardy := B.cardy
  shortArc := B.shortArc

def AtlasPower : Prop :=
  ∃ q C p R₀ : ℝ, 0 < q ∧ 0 ≤ C ∧ 0 < p ∧ p < 1 ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U → Nonempty (Atlas U (radius U ^ (-q)) C p)

theorem AtlasPower.arena (h : AtlasPower) : ArenaPower := by
  obtain ⟨q,C,p,R₀,qp,cp,pos,gap,build⟩ := h
  obtain ⟨N,hn⟩ := eventually_atTop.mp (fine_eventually qp cp)
  refine ⟨q,C,p,max R₀ N,qp,cp,pos,gap,?_⟩
  intro U dom big
  obtain ⟨r,n⟩ := max_le_iff.mp big
  obtain ⟨B⟩ := build U dom r
  exact ⟨B.arena (hn _ n).tiny⟩

theorem AtlasPower.transform_power (h : AtlasPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.arena.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
