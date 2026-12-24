import KiwiLean.R412.GreedyRoad
import KiwiLean.R412.RenderedOrders
import KiwiLean.R412.TapeGeometry
import KiwiLean.R412.TapeInstall

/-!
# R412: the computed three-stage experiment and installed host

All three tapes and both deterministic orders are linked on one
and the same outcome. The interpolation and real lift data serve
only as witnesses in the guarantee. Each output piece uses the
computed greedy list from the accepted report. This is not a
whole-program runtime statement.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact PrivateGrid

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

variable {Z M : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype M]
  {f : Interpolation R.graph Z} {T : Host Z E} {U₀ : B → Type*}
  {A₀ : E → ProjectionAxis X R.D}

variable [DecidableEq B] [DecidableEq E] [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

theorem Ports.from_roll (x : X) (o : List E) (ho : ∀ e, e ∈ o)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu' : ∀ x, u x = true ↔ R.aux x) {r : List C.Pick} (hr' : ∀ a, a ∈ r)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (W : P.Anchors) (X₀ : R.Exterior)
    (folding : Routing.Tracks f T R.D M)
    (hw : 1 ≤ R.W) (hm : Fintype.card M ≤ R.b)
    (hl : ∀ x y, dist (f.send x) (f.send y) ≤ 5 → gd R.graph x y ≤ R.D)
    (Z₀ : R.plan.Projections T A₀ f.send U₀)
    (sites : ∀ e, (A₀ e).Sites (R.steps e))
    (hag : ∀ e, R.ruler e =
      (sites e).ruler (R.ruler e).paired (R.ruler e).tied (R.ruler e).norm_ge)
    (hj : ∀ e x y, (R.ruler e).paired.Adj x y → |(A₀ e).t x - (A₀ e).t y| ≤ 1)
    (hz : ∀ e x y, (R.ruler e).tied x y → (A₀ e).t x = (A₀ e).t y)
    (hi : ∀ e, ∀ x ∈ R.support e, ∀ y ∈ R.support e, R.graph.Adj x y →
      ∀ q ∈ Set.Ioc ((A₀ e).t x) ((A₀ e).t y), T.atPos e q ∈ f.arc x y)
    (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let bad := fun w => C.roll raw u x w = none
    prob bad ≤ 7/8 ∧ (∃ t : ℝ, HasSum (rejectPrefix bad) t ∧ t ≤ 8) ∧
    ∀ w s, C.roll raw u x w = some s → s.report.charge ≤ Program.limit R ∧
      ∃ (V₁ : R.Trial) (V₂ : Series V₁.D (levels (Fintype.card X)) R.M)
        (D : C.Choice V₁ H V₂ s.grid) (Z : E → Course X),
        V₁.Explains s.report ∧ V₂.color = s.colors ∧ s.grid = w.2.2 ∧
        (s.display N.flags name r).Depicts (N.table D) ∧
        Skeleton D (S.roads P H) Z ∧
        (∀ e, (Z e).order =
          (B₀.sockets.blueprint (Fintype.card V) o r).orders (C.menu raw u) R.tables s e) ∧
        Certified H₀ G (Sum.inl ∘ A.inc)
          (2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28))
          ((B₀.sockets.blueprint (Fintype.card V) o r).result (C.menu raw u) R.tables s) := by
  have hm' : Fintype.card E ≤ R.b := by exact_mod_cast H.edge_count
  have hb' : 1 ≤ R.b := Fintype.card_pos.trans_le hm'
  have G₀ := data htree H.connected (W.classes H (P.short H U X₀))
    folding hb' H.delta hw H.unit hm (Tracks.Anchors.count H) hm' hl
  have Q : R.sheet.Transport f T :=
    R.plan.transport (S := R.sheet) (G := f) (axis := A₀) rfl Z₀.centered sites hag hj hz
    (fun e => P.projects H U K (hz e) (hi e))
  obtain ⟨hb₀,hc₀⟩ := C.roll_success hr hu' H G₀ Q x U
  refine ⟨hb₀,hc₀,fun w s hs' => ?_⟩
  obtain ⟨hc,V₁,V₂,hV₁,hV₂,hw₂,hg⟩ := C.roll_spec hr hu' H G₀ Q x hs'
  obtain ⟨D,a,hD⟩ := N.display_ready hV₁ H hV₂ hr' htree U K S.has_aux hg
  have hv : ∀ y, y ∈ R.tables.vertices := fun _ => mem_toList.mpr (mem_univ _)
  obtain ⟨Z,sk,he',_,_,hp⟩ := a.greedy_layout U K (S.roads P H) (road_fits D U g)
    (inverse_of_tracks axis D P U a.placed.toCompatible hδ) hD hv (Sockets.width_eq hV₁)
    A hs ha (W.near H hδ)
    (f := id) (back := id) (fun _ => rfl) (fun _ _ => False) hV hu hb hd he ht hx hW
  rw [reinsert_identity] at hp
  let J₀ := B₀.sockets.blueprint (Fintype.card V) o r
  have he'' (e : E) : (Z e).order = J₀.orders (C.menu raw u) R.tables s e := by
    unfold J₀
    rw [B₀.sockets.orders_eq]
    exact he' e
  exact ⟨hc,V₁,V₂,D,Z,hV₁,hV₂,hw₂,hD,sk,he'',B₀.certify A hs sk hp ho he''⟩

#print axioms Ports.from_roll
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
