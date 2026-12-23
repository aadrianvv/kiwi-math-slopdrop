import KiwiLean.R412.SearchNumberedWitness
import KiwiLean.R412.SearchClockReadOrder
import KiwiLean.R412.TapeWitness

/-! No chosen LP ordering is needed for the random-clock success bound.
Rows may be visited in any complete supplied order, vertices in any complete
source list, and columns through any supplied bijection. This concerns the
actual random-clock solver stage, not the subsequent panel selection and
subdivision output or the bit-time of a complete embedding algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock

variable {X J I : Type} {B L E : Type} [Fintype L] [Fintype X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m)

/-- The algebraic chart rules do not change under a column renumbering.
Both appearances of the column map, for coordinates and for ruler axes,
are replaced consistently. -/
def numberedTables : Tables X (J×I×X) L E R.N m R.steps :=
  {R.tables with coor := R.sheet.coor Jc.toEmbedding, columns := R.sheet.axes Jc.toEmbedding}

theorem numbered_match (H : R.LocalTests) :
    (R.numberedTables Jc).Matches Jc.toEmbedding R.aux R.b := by
  obtain ⟨_,v,l,K,b,s,sup,rs,ps,tr,left,sites,norm,_⟩ := H.tables_match
  exact ⟨rfl,v,l,K,b,s,sup,rs,ps,tr,left,sites,norm,fun _ _ => rfl⟩

def listedTables (xs : List X) : Tables X (J×I×X) L E R.N m R.steps :=
  {R.numberedTables Jc with vertices := xs}

variable {R} [DecidableEq X] {Y : Type*} [MetricSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E}

def ListedAlignment (xs : List X) (all : ∀ x, x ∈ xs) (y : Point m)
    (Q : Clock X (J×I×X) R.M R.N m) : Prop :=
  ∃ A : Clock X (J×I×X) R.M R.N m,
    R.sheet.Aligned Jc.toEmbedding R.aux R.b y A ∧ Q=A.relist xs all

theorem listed_supplies (H : R.LocalTests) (G : R.sheet.Data F R.b) (x : X)
    (xs : List X) (all : ∀ x, x ∈ xs) :
    RandomClock.Supplies (R.sheet.matrix Jc.toEmbedding).feasible (R.sheet.coor Jc.toEmbedding)
      xs ((R.listedTables Jc xs).kit R.M) (R.ListedAlignment Jc xs all) := by
  intro y hy
  let A := H.toChecks.schedule x
  obtain ⟨C,O⟩ := A.prepare G hy
  obtain ⟨C',O'⟩ := O.align A hy
  have B := (R.numbered_match Jc H).models O'
  refine ⟨C'.relist xs all,?_,(C'.relist_input xs all).mpr O'.input,O'.coor,rfl,O'.values,C',O',rfl⟩
  exact ⟨B.values,B.coor,rfl,B.labels,B.K,B.b,B.s,B.profile,B.blocked⟩

/-- Each attempt uses the concrete clock's coins. This is a geometric
certificate plus ordinary complete lists, not an assumption that an LP
solution is the same under two orderings. -/
theorem listed_trials [MeasurableSpace Y] [BorelSpace Y]
    [DecidableEq (R.sheet.Rows (m := m))]
    (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)
    (xs : List X) (all : ∀ x, x ∈ xs) (rows : List (R.sheet.Rows (m := m)))
    (hr : ∀ i, i ∈ rows) :
    let S := R.sheet
    let P := S.matrix Jc.toEmbedding
    let Q := (R.listedTables Jc xs).kit R.M
    let f := RandomClock.solve P rows (Tests.blockBits R.enc) (S.coor Jc.toEmbedding) xs Q x
      (Program.pos R x) (RandomClock.attempts (Fintype.card X) R.M R.N m)
    (2*PrivateGrid.mass (fun u => f u = none) ≤ Fintype.card (RandomClock.Tape X R.M R.N m (RandomClock.attempts (Fintype.card X) R.M R.N m))) ∧
      ∃ e : ℝ, HasSum (PrivateGrid.rejectPrefix (fun u => f u=none)) e ∧ e ≤ 2 := by
  intro S P Q f
  let Hs := R.listed_supplies Jc H G x xs all
  have n := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  let : Nonempty X := ⟨x⟩
  obtain ⟨a,b,c,d,e⟩ := R.precision n
  have bits := R.sheet.short Jc.toEmbedding a b c d ((H.toChecks.schedule x).charts.local_size e)
  obtain ⟨w,hw,hbase⟩ := U.printed_witness G Jc
  have hm : 0 < m := by
    have he := ((Fintype.card_congr Jc).trans (Fintype.card_fin m)).symm.trans R.sheet.columns_card
    exact he.symm ▸ R.sheet.size_pos
  exact ⟨Hs.half hr (S.boxed _) bits hbase hw hm (ScaleTable.depth_pos R.b n)
    (ScaleTable.cardinal R.b) x (Program.pos R x) le_rfl,
    Hs.expected hr (S.boxed _) bits hbase hw hm (ScaleTable.depth_pos R.b n)
      (ScaleTable.cardinal R.b) x (Program.pos R x) le_rfl⟩

/-- The good row assertion is universal in the random tape, not just an
existence statement for one favorable choice. Every solved result represents
a genuine geometric clock with the *same* colored tower, full history, and
verified complete/passing output after replacing the source ordering. -/
theorem listed_history [MeasurableSpace Y] [BorelSpace Y]
    [DecidableEq (R.sheet.Rows (m := m))]
    (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)
    (xs : List X) (all : ∀ x,x ∈ xs) (rows : List (R.sheet.Rows (m := m)))
    (hr : ∀ i,i ∈ rows) :
    let S := R.sheet
    let P := S.matrix Jc.toEmbedding
    let Q := (R.listedTables Jc xs).kit R.M
    let B := Tests.blockBits R.enc
    let K := cutBound R.N (Fintype.card X)
    let ts := RandomClock.attempts (Fintype.card X) R.M R.N m
    ∀ (u : RandomClock.Tape X R.M R.N m ts) (s : Progress (Tower X R.M) m),
      RandomClock.solve P rows B (S.coor Jc.toEmbedding) xs Q x (Program.pos R x) ts u=some s →
        P.feasible s.x ∧ Precision s.x (solutionBits m (Fintype.card (S.Rows (m := m))) B K) ∧
          s.charge ≤ lpInspections m (Fintype.card (S.Rows (m := m))) rows.length B K ∧
        ∃ (C : Clock X (J×I×X) R.M R.N m) (W : History X R.M),
          S.Aligned Jc.toEmbedding R.aux R.b s.x C ∧ C.Complete W ∧ C.Passing W ∧
            W.previous 0=Clock.initial X ∧ s.found=some W.tower ∧ W.tower.SelfNamed := by
  intro S P Q B K ts u s hs
  have ss := R.listed_supplies Jc H G x xs all
  have n := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  let : Nonempty X := ⟨x⟩
  obtain ⟨a,b,c,d,e⟩ := R.precision n
  have bits := R.sheet.short Jc.toEmbedding a b c d ((H.toChecks.schedule x).charts.local_size e)
  obtain ⟨z,hz,hbase⟩ := U.printed_witness G Jc
  have he := ((Fintype.card_congr Jc).trans (Fintype.card_fin m)).symm.trans R.sheet.columns_card
  have hm : 0 < m := he.symm ▸ R.sheet.size_pos
  obtain ⟨hy,hp,hc,A,ha,C,W,_,⟨D,O,eq⟩,_,_,hw,h₀,tw,nam,pass⟩ :=
    ss.solved hr (S.boxed _) bits hbase hz hm hs
  subst C
  exact ⟨hy,hp,hc,D,W,O,(D.relist_complete xs all W).mp hw,(D.relist_passing xs all W).mp pass,
    h₀,tw.symm ▸ ha,tw.symm ▸ nam⟩

#print axioms listed_history
#print axioms listed_supplies
#print axioms listed_trials
end KiwiLean.R412.Routing.Scheme
