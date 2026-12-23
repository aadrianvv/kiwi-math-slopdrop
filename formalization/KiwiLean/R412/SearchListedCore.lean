import KiwiLean.R412.SearchOrderedDisplay
import KiwiLean.R412.PrintedProgram
import KiwiLean.R412.SearchCanonicalSignals
import KiwiLean.R412.SearchMenuEquivalence
import KiwiLean.R412.GuardPermit
import KiwiLean.R412.SearchListedPreflight
import KiwiLean.R412.SearchCanonicalReport
import KiwiLean.R412.GuessSearch
import KiwiLean.R412.RenderedOrders
import KiwiLean.R412.GreedyRoad
import KiwiLean.R412.CatalogueTemporary
import KiwiLean.R412.RoadFit
import KiwiLean.R412.InverseTable
import KiwiLean.R412.RulerSites
import KiwiLean.R412.RationalTemporary
import KiwiLean.R412.PriceComplete
import KiwiLean.R412.PriceSubmit

/-! The listed finite experiment: compiles mutually dependent transport and semantic layers in one environment. -/

section
-- SearchBlueprintMatch

/-! A physical installation supplies only static, type-checked socket
fields, and the stock script supplies its ordered trace. The entire
prepared drawing program then produces exactly the same ordered lists
and priced ribbon frame on its *own* tape and source-vertex order. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Perturbation.Exact.Blueprint
open Adaptive Bump.Exact Shifts.Exact Routing
variable {X I E A A' Λ Λ' L F Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [DecidableEq F] {N m M l k : ℕ} {n:E→ℕ}
  {P : Blueprint X E A F Y} {P' : Blueprint X E A' F Y} {i : A ≃ A'}

structure SameDrawing (P : Blueprint X E A F Y) (P' : Blueprint X E A' F Y) (i : A ≃ A') : Prop where
  port : P.port=P'.port
  names : ∀j,(P.name j).SameDisplay (P'.name (i j))
  order : P.picks.map i=P'.picks
  left : P.left=P'.left
  right : P.right=P'.right
  closed : P.closed=P'.closed
  edges : P.edges=P'.edges
  piece : P.piece=P'.piece
  src : P.src=P'.src
  dst : P.dst=P'.dst
  metric : P.d=P'.d
  size : P.size=P'.size

namespace SameDrawing
variable (h : SameDrawing P P' i) (Z : Menu X I E Λ) (Z' : Menu X I E Λ')
  (Q : Tables X I L E N m n) (a : Accepted X E M m l k) (delta:Z.Δ=Z'.Δ)
include h in
omit [DecidableEq F] in
theorem display : a.display P.port P.name P.picks=a.display P'.port P'.name P'.picks := by
  rw [h.port,←h.order]
  exact a.display_read P'.port P.name P'.name i h.names P.picks

include h delta in
omit [DecidableEq F] in
theorem orders : P.orders Z Q a=P'.orders Z' Q a := by
  funext e
  simp only [Blueprint.orders,h.display a,h.left,h.right,h.closed,h.metric,delta]

include h delta in
theorem frame : P.result Z Q a=P'.result Z' Q a := by
  simp only [result,h.edges,h.piece,h.src,h.dst,h.closed,h.metric,h.size,h.orders Z Z' Q a delta]

#print axioms orders
#print axioms frame
end SameDrawing
end KiwiLean.R412.Perturbation.Exact.Blueprint

end

section
-- SearchListedGrid

/-! A true reindexed report passes the actual script's deterministic grid
preflight. Its shield drops no feasible pair, and its visible arithmetic
overload is exactly the geometric crowd event of the recovered trial. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 55000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid Shifts.Exact
variable {X J I B L E V : Type} [Fintype L] [Fintype X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X)
  [Fintype V] [Fintype B] [DecidableEq B] [DecidableEq E] (C : R.Catalogue)
  (Z : Menu X (J×I×X) E V) {j : V ≃ C.Test} {raw : E→X→ℚ} {mask : X→Bool}
  (mt : Z.SameTests (C.menu raw mask) j) (hm : ∀x,mask x=true ↔ R.aux x)
  {s : Report X E R.M m} {A : R.Trial} (H : R.LocalTests) (hs : A.Explains (R.canonicalReport Jc s))
  (W : Series A.D (levels (Fintype.card X)) R.M)

include mt hm H hs in
theorem listed_grid (hp : R.Pins) (σ : Grid X E R.b) :
    let Q:=R.listedTables Jc xs
    Z.tryGrid Q R.auxiliary s W.color σ = (Z.filterGrid Q s W.color σ).map some := by
  intro Q
  let V' := C.menu raw mask
  let n := levels (Fintype.card X)
  let t:=R.canonicalReport Jc s
  have B := mt.bins (Q:=Q) (Q':=R.tables) (r:=s) (r':=t) rfl rfl rfl rfl rfl R.auxiliary n
  apply Z.tryGrid_eq Q R.auxiliary s (mt.extras.trans (C.extra_eq hm))
    ((B.permit_eq _ _ _).trans (C.permit (raw:=raw) (u:=mask) H hs))
  intro a x y
  let i := j a
  calc
    _ = (V'.bins R.tables R.auxiliary t n).share W.color i σ x y := B.share _ _ _ W.color σ a x y
    _ = (V'.names i).sharing t.S t.d W.color (V'.width i) σ x y :=
      hs.unshielded H W hp (C.panel i.1.1) i.1.2 _ σ x y
    _ = _ := by
      change _ = (Z.names a).sharing s.S s.d W.color (Z.width a) σ x y
      rw [mt.widths]
      exact ((mt.names a).display.ordinary s.S s.d W.color _ σ x y).symm

include mt hm H hs in
theorem listed_fails (σ : Grid X E R.b) :
    Z.fails (R.listedTables Jc xs) s W.color σ=true ↔ A.crowded W (C.jobs A H) C.radius σ := by
  have he:=mt.fails (Q:=R.listedTables Jc xs) (r:=s) (Q':=R.tables) (r':=R.canonicalReport Jc s)
    rfl rfl rfl rfl rfl W.color σ
  exact (congrArg (fun a : Bool=>a=true) he).to_iff.trans (C.fails H hs W hm (raw:=raw) σ)

#print axioms listed_grid
#print axioms listed_fails
end KiwiLean.R412.Routing.Scheme

end
end

section
-- SearchListedRound

/-! No change in tape is needed at any stage. An accepted ordered raw
round yields that very grid and paint with a genuine noncrowded geometric
trial, and all deterministic reject-as-invalid branches are impossible
on a semantically sound row and a coherent finite menu. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock Perturbation Perturbation.Exact PrivateGrid Shifts.Exact
variable {X J I B L E V : Type} [Fintype L] [Fintype X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X) (all : ∀z,z∈xs)
  [Fintype V] [Fintype B] [DecidableEq B] [DecidableEq E] (C : R.Catalogue)
  (Z : Menu X (J×I×X) E V) {j : V ≃ C.Test} {mask : X→Bool}
  (mt : Z.SameTests (C.menu Z.raw mask) j) (hm : ∀x,mask x=true ↔ R.aux x)
  (raw : ∀e z,(Z.raw e z:ℝ)=(R.ruler e).ρ z) (hD : Z.D=R.D)
  (forb : Z.forbidden=(C.menu Z.raw mask).forbidden)
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E} [DecidableEq (R.sheet.Rows (m:=m))]
  (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)
  (rows : List (R.sheet.Rows (m:=m))) (hr : ∀i,i∈rows) {v t : ℕ}
  (w : Supply X E R.M R.N m (levels (Fintype.card X)) (gridSize (Fintype.card X)) v t)

include raw hD forb all hr G H U mt hm in
theorem listed_guarded_round (hp : R.Pins) :
    let Q:=R.listedTables Jc xs
    let P:=R.sheet.matrix Jc.toEmbedding
    let b:=Tests.blockBits R.enc
    Z.guarded Q P rows b x R.auxiliary (Program.pos R x) w =
      (Z.run Q P rows b x (Program.pos R x) w).map some := by
  intro Q P b
  apply Z.guarded_eq Q P rows b x R.auxiliary (Program.pos R x) all w
    (R.listed_preflight Jc Z H G U x xs all rows hr _ w.1)
  intro s gen
  obtain ⟨_,A,hs⟩:=R.listed_generated_report Jc C Z H G U x xs all rows hr mask hm raw hD mt.delta forb w.1 s gen
  exact ⟨A.D,hs.metric,fun W=>R.listed_grid Jc xs C Z mt hm H hs W hp w.2.2⟩

include raw hD forb all hr G H U mt hm in
theorem listed_round_semantics (a : Accepted X E R.M m (levels (Fintype.card X)) (gridSize (Fintype.card X))) :
    let Q:=R.listedTables Jc xs
    let P:=R.sheet.matrix Jc.toEmbedding
    let b:=Tests.blockBits R.enc
    Z.run Q P rows b x (Program.pos R x) w=some a →
      a.report.charge ≤ lpInspections m (Fintype.card (R.sheet.Rows (m:=m))) rows.length b (cutBound R.N (Fintype.card X)) ∧
      ∃ (A:R.Trial) (W:Series A.D (levels (Fintype.card X)) R.M),
        A.Explains (R.canonicalReport Jc a.report) ∧ W.color=a.colors ∧ a.grid=w.2.2 ∧
          ¬A.crowded W (C.jobs A H) C.radius a.grid := by
  intro Q P b ha
  obtain ⟨gen,paint,grid,assigned⟩:=(Z.run_iff Q).mp ha
  obtain ⟨charge,A,hs⟩:=R.listed_generated_report Jc C Z H G U x xs all rows hr mask hm raw hD mt.delta forb w.1 a.report gen
  obtain ⟨W,hw⟩:=paint_spec (show Scores a.report.d A.D from hs.metric) all paint
  refine ⟨charge,A,W,hs,hw,assigned,?_⟩
  intro hh
  have wrong:=(R.listed_fails Jc xs C Z mt hm H hs W a.grid).mpr hh
  rw [hw,assigned,grid] at wrong
  contradiction

#print axioms listed_guarded_round
#print axioms listed_round_semantics
end KiwiLean.R412.Routing.Scheme

end
end

section
-- SearchSubmitWins

/-! Winning is invariant under the program's final fixed boxing of the
verified frame. State the reply condition at the level of its actual
submission function; this prevents elaborators from expanding a raw
clock-tape cardinality just to discover the type of a bound variable. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 130000
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Perturbation.Exact PrivateGrid
variable {V A B : Type} {H : Diagram A B} (C : Code V H) [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] (g : Adj V) (K : ℝ)

def GuaranteesPrice {Ω F : Type} (out : Ω→Guarded (F×ℚ)) (K:ℝ) : Prop :=
  ∀ u,out u ≠ none → ∃z,out u=some (some z) ∧ (z.2:ℝ)≤K

def Code.submission (u : C.Tape) :=
  C.print.submit C.chart C.scales C.problem C.order C.bits C.base C.aux C.diagram C.vertex
    g C.includeV C.positive u

theorem Code.wins_of_submission (h : GuaranteesPrice (C.submission g) K) : C.Wins g K := by
  intro u ok
  have yes : C.submission g u ≠ none := fun h => ok (by change (C.submission g u).map _=none;rw [h];rfl)
  obtain ⟨z,hez,cap⟩:=h u yes
  exact ⟨C.box z,by change (C.submission g u).map _=some (some (C.box z));rw [hez];rfl,cap⟩

/-- Dependent source and output types are inside the packet. Syntactically
unrelated printouts can consequently be compared in a homogeneous type
without normalizing the clock bound or a product of candidate tapes. -/
structure SubmissionPacket where
  domain : Type
  frame : Type
  run : domain → Guarded (frame×ℚ)

def SubmissionPacket.good (a : SubmissionPacket) (k : ℝ) : Prop := GuaranteesPrice a.run k

def Code.submissionPacket : SubmissionPacket :=
  ⟨C.Tape,Frame (C.X ⊕ C.Z) C.split.Gap,C.submission g⟩

theorem Code.wins_of_packet (h : (C.submissionPacket g).good K) : C.Wins g K :=
  C.wins_of_submission g K h

#print axioms Code.wins_of_submission
#print axioms Code.wins_of_packet
end KiwiLean.R412.Routing

end

section
-- SearchActualGreedyLayout

/-! The geometry of the real greedy output for an arbitrary (possibly repeated) source list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Markers
namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact Shifts.Exact Stretch.Cone.Run
variable {X J I B L E V : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests) [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [DecidableEq B] [DecidableEq E]

theorem Ports.actual_greedy_layout (xs : List X) (all : ∀z,z∈xs) (s : R.Rounded)
    (r : List C.Pick) (hr : ∀a,a∈r) (A : R.Trial) (W : Series A.D (levels (Fintype.card X)) R.M)
    (sm : A.Explains s.report) (colors : W.color=s.colors)
    (good : ¬A.crowded W (C.jobs A H) C.radius s.grid)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (aug : Augmentation G R.graph) (hs : G.Connected)
    (edge : ∀ x y, G.Adj x y → R.graph.Adj (aug.inc x) (aug.inc y)) (anchors : P.Anchors)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let cap:=2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)
    ∃ (D : C.Choice A H W s.grid) (Z : E→Course X), Skeleton D (S.roads P H) Z ∧
      (∀e,(Z e).order=(Lane.ofDisplay (s.display N.flags name r) xs (Sockets.width (R:=R) s)
        e (R.ruler e).left (R.ruler e).right ((S.roads P H) e).internal).greedy R.graph.dist) ∧
      ∀x y, gd G x y≤distance (layout R.graph Z) (aug.inc x) (aug.inc y) ∧
        (distance (layout R.graph Z) (aug.inc x) (aug.inc y):ℝ)≤cap * gd G x y := by
  intro cap
  obtain ⟨D,ready,dep⟩:=N.display_ready sm H (s:=s) colors hr htree U K S.has_aux good
  obtain ⟨Z,sk,ord,_,_,hp⟩:=ready.greedy_layout U K (S.roads P H) (road_fits D U g)
    (inverse_of_tracks axis D P U ready.placed.toCompatible hδ) dep all (Sockets.width_eq (s:=s) sm)
    aug hs edge (anchors.near H hδ) (f:=id) (back:=id) (fun _=>rfl) (fun _ _=>False) hV hu hb hd he ht hx hW
  rw [reinsert_identity] at hp
  exact ⟨D,Z,sk,ord,hp⟩

#print axioms Ports.actual_greedy_layout
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing

end
end

section
-- SearchReportDisplay

/-! Making a new numbering of the LP point preserves the full ordered
classifier search and its displayed greedy geometry. The two dimensions
may differ; only the four fields actually read by the display must agree. -/
set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact.Accepted
open Shifts.Exact
variable {X E A : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {M l k m m' : ℕ} (s : Accepted X E M m l k) (t : Accepted X E M m' l k)
  (sig : s.report.S=t.report.S) (d : s.report.d=t.report.d)
  (c : s.colors=t.colors) (g : s.grid=t.grid) (port : E→X→Bool) (name:A→Name X E)
include sig d c g in
theorem locate_trace (x : X) (r : List A) : s.locate port name x r=t.locate port name x r := by
  have cand (p:A) : s.candidate port name x p=t.candidate port name x p := by
    simp only [candidate,sig,d,c,g]
  induction r with
  | nil => rfl
  | cons p rr ih =>
    simp only [locate,cand]
    cases t.candidate port name x p <;> first | exact ih | rfl

include sig d c g in
theorem display_trace (r : List A) : s.display port name r=t.display port name r := by
  have loc (x:X) := s.locate_trace t sig d c g port name x r
  simp only [display,loc,sig]

#print axioms locate_trace
#print axioms display_trace
end KiwiLean.R412.Perturbation.Exact.Accepted

end

section
-- SearchListedFramePrice

/-! The arbitrary successful raw trial yields the actual verifier's positive
price at the claimed bound. The greedy tour may differ with the input
vertex order: it is modeled directly, not identified with a canonical tour. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Markers
namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact PrivateGrid Shifts.Exact Stretch.Cone.Run
variable {X J I B L E V V₀ E₀ Y F : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests) [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y] [Fintype F] [Fintype E₀]
  [DecidableEq B] [DecidableEq E] {H₀ : Diagram V₀ E₀}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X) (all : ∀z,z∈xs)
  (raw : E → X → ℚ) (mask : X→Bool)
  (a : Accepted X E R.M m (levels (Fintype.card X)) (gridSize (Fintype.card X)))

include all in
theorem Ports.listed_frame_price (g₀ : Adj V) (hg₀ : Represents g₀ G) (o : List E) (ho : ∀e,e∈o)
    (r : List C.Pick) (hr : ∀a,a∈r) (A : R.Trial) (W : Series A.D (levels (Fintype.card X)) R.M)
    (model : A.Explains (R.canonicalReport Jc a.report)) (colors : W.color=a.colors)
    (good : ¬A.crowded W (C.jobs A H) C.radius a.grid)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (aug : Augmentation G R.graph) (hs : G.Connected)
    (edge : ∀ x y, G.Adj x y → R.graph.Adj (aug.inc x) (aug.inc y))
    (anchors : P.Anchors) (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let Q:=R.listedTables Jc xs
    let B:=B₀.sockets.blueprint (Fintype.card V) o r
    let cap:=2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)
    let out:=B.result (C.menu raw mask) Q a
    ∃q:ℚ,out.verify (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex g₀
      (Sum.inl ∘ aug.inc) (Fintype.card X)=some q ∧ (q:ℝ)≤cap := by
  intro Q B cap out
  let s : R.Rounded := ⟨R.canonicalReport Jc a.report,a.colors,a.grid⟩
  have sm : A.Explains s.report:=model
  obtain ⟨D,Z,sk,ord,hp⟩:=S.actual_greedy_layout P H xs all s r hr A W sm colors good htree U K hδ g
    aug hs edge anchors hV hu hb hd he ht hx hW
  have disp : s.display N.flags name r=a.display N.flags name r :=
    s.display_trace a rfl rfl rfl rfl N.flags name r
  have orders (e) : (Z e).order=B.orders (C.menu raw mask) Q a e := by
    change (Z e).order=(Lane.ofDisplay (a.display N.flags name r) xs (Sockets.width (R:=R) s) e
      (R.ruler e).left (R.ruler e).right ((S.roads P H) e).internal).greedy R.graph.dist
    simpa only [disp] using ord e
  have cert:=B₀.certify aug hs sk hp ho orders
  have lnz : 0 ≤ Real.log (2*(Fintype.card V:ℝ)) := Real.log_nonneg (by
    have hh : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast hV
    linarith)
  have hc : 0 ≤ cap := by dsimp [cap];have := Polylog.factor_pos h p; positivity
  exact B₀.verify aug sk ho orders hg₀ hc cert

#print axioms Ports.listed_frame_price
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing

end
end

section
-- SearchListedSubmit

/-! The exact noncanonical printed attempt wins at the geometric scale: a
real output or retry, never a spurious deterministic failure. Transferring
the physical data uses only static component matches, not a purported
win condition on the code. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Markers
namespace Scheme.Catalogue.Junctions
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid Shifts.Exact Stretch.Cone.Run
variable {X J I B L E V V₀ E₀ Y F Λ Γ : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests) [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y] [Fintype F] [Fintype E₀] [Fintype Λ]
  [DecidableEq B] [DecidableEq E] {H₀ : Diagram V₀ E₀}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) (xs : List X) (all : ∀z,z∈xs)
  [DecidableEq (R.sheet.Rows (m:=m))]
  (Z : Menu X (J×I×X) E Λ) {j : Λ ≃ C.Test} {mask : X→Bool}
  (mt : Z.SameTests (C.menu Z.raw mask) j) (hm : ∀x,mask x=true ↔ R.aux x)
  (raw : ∀e z,(Z.raw e z:ℝ)=(R.ruler e).ρ z) (hD : Z.D=R.D)
  (forb : Z.forbidden=(C.menu Z.raw mask).forbidden)
  {Tg : Type} [MetricSpace Tg] [MeasurableSpace Tg] [BorelSpace Tg]
  {f : Interpolation R.graph Tg} {T : Host Tg E} (M : R.sheet.Data f R.b) (U' : R.sheet.Transport f T)
  (x : X) (rows : List (R.sheet.Rows (m:=m))) (hr : ∀i,i∈rows)
  {v t : ℕ} (w : Supply X E R.M R.N m (levels (Fintype.card X)) (gridSize (Fintype.card X)) v t)

include raw hD forb all hr M H U' mt hm in
theorem Ports.listed_submit_wins (g₀ : Adj V) (hg₀ : Represents g₀ G) (o : List E) (ho : ∀e,e∈o)
    (r : List C.Pick) (complete : ∀a,a∈r) (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (aug : Augmentation G R.graph) (hs : G.Connected)
    (edge : ∀ x y, G.Adj x y → R.graph.Adj (aug.inc x) (aug.inc y))
    (anchors : P.Anchors) (B₀ : Linkage (S.roads P H) H₀ Y F)
    (blue : Blueprint X E Γ B₀.split.Gap F) {pick : Γ ≃ C.Pick}
    (design : blue.SameDrawing (B₀.sockets.blueprint (Fintype.card V) o r) pick)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let Q:=R.listedTables Jc xs
    let P₀:=R.sheet.matrix Jc.toEmbedding
    let b:=Tests.blockBits R.enc
    let cap:=2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)
    let out:=blue.submit Z Q P₀ rows b x R.auxiliary (B₀.split.diagram.turn B₀.flip)
      B₀.sockets.vertex g₀ (Sum.inl ∘ aug.inc) (Program.pos R x) w
    out ≠ none → ∃ z,out=some (some z) ∧ (z.2:ℝ)≤cap := by
  intro Q P₀ b cap out nonempty
  have guard:=R.listed_guarded_round Jc xs all C Z mt hm raw hD forb H M U' x rows hr w U
  let Z' := C.menu Z.raw mask
  let J' := B₀.sockets.blueprint (Fintype.card V) o r
  let examine:=fun a : Accepted X E R.M m (levels (Fintype.card X)) (gridSize (Fintype.card X)) =>
    blue.examine Z Q (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex g₀ (Sum.inl ∘ aug.inc) a
  have out_eq : out=((Z.run Q P₀ rows b x (Program.pos R x) w).map some).map (fun c=>c.bind examine) := by
    change (Z.guarded Q P₀ rows b x R.auxiliary (Program.pos R x) w).map (fun c=>c.bind examine) = _
    exact congrArg (fun z : Guarded (Accepted X E R.M m (levels (Fintype.card X)) (gridSize (Fintype.card X))) =>
      z.map fun c=>c.bind examine) guard
  cases inp : Z.run Q P₀ rows b x (Program.pos R x) w with
  | none => exact (nonempty (by rw [out_eq,inp];rfl)).elim
  | some a =>
    obtain ⟨_,A,W,model,col,_,good⟩:=R.listed_round_semantics Jc xs all C Z mt hm raw hD forb H M U' x rows hr w a inp
    obtain ⟨q,price,cut⟩:=S.listed_frame_price P H Jc xs all Z.raw mask a g₀ hg₀ o ho r complete A W model col good
      htree U K hδ g aug hs edge anchors B₀ hV hu hb hd he ht hx hW
    have same : blue.result Z Q a=J'.result Z' Q a:=design.frame Z Z' Q a mt.delta
    have good' : (blue.result Z Q a).verify (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex g₀
        (Sum.inl ∘ aug.inc) (Fintype.card X)=some q:=same.symm ▸ price
    refine ⟨(blue.result Z Q a,q),?_,cut⟩
    rw [out_eq,inp]
    change some (((blue.result Z Q a).verify (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex
      g₀ (Sum.inl ∘ aug.inc) (Fintype.card X)).map fun v => (blue.result Z Q a,v))=_
    exact congrArg some (Option.map_eq_some_iff.mpr ⟨q,good',rfl⟩)

#print axioms Ports.listed_submit_wins
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing

end
end
