import KiwiLean.R412.PriceProposal

/-!
# R412: actual acceptance is certain on every completed true guess

In particular replacing the geometric witnesses by the executable
verifier cannot turn even one completed draw of a true guess into
a rejection. The objective tested by the final comparison is the
measured expansion, not a nominal bound of the guessing procedure.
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

variable [Fintype F] [Fintype E₀]
open Stretch.Cone.Run

theorem Ports.propose_true (x : X) (g₀ : Adj V) (hg₀ : Represents g₀ G) (o : List E) (ho : ∀ e, e ∈ o)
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
    ∀ w, let result := B₀.propose raw u x o r g₀ A.inc w
         result ≠ none → ∃ Q q, result = some (some (Q,q)) ∧
          Certified H₀ G (Sum.inl ∘ A.inc) q Q ∧
          (q:ℝ) ≤ 2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) := by
  have hm' : Fintype.card E ≤ R.b := by exact_mod_cast H.edge_count
  have hb' : 1 ≤ R.b := Fintype.card_pos.trans_le hm'
  have G₀ := data htree H.connected (W.classes H (P.short H U X₀))
    folding hb' H.delta hw H.unit hm (Tracks.Anchors.count H) hm' hl
  have Q : R.sheet.Transport f T :=
    R.plan.transport (S := R.sheet) (G := f) (axis := A₀) rfl Z₀.centered sites hag hj hz
    (fun e => P.projects H U K (hz e) (hi e))
  obtain ⟨_,_,hh⟩ := S.from_roll P H x o ho hr hu' hr' htree U K hδ g A hs ha W X₀
    folding hw hm hl Z₀ sites hag hj hz hi B₀ hV hu hb hd he ht hx hW
  intro w result hw'
  let J₀ := B₀.sockets.blueprint (Fintype.card V) o r
  let Z := C.menu raw u
  let test := fun a : R.Rounded => J₀.examine Z R.tables (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex
    g₀ (Sum.inl ∘ A.inc) a
  have heq : result = (C.guard raw u x w).map (fun c => c.bind test) := rfl
  rw [C.guard_eq hr hu' H G₀ Q x U] at heq
  cases hs' : C.roll raw u x w with
  | none => exact (hw' (by rw [heq,hs']; rfl)).elim
  | some s =>
    obtain ⟨_,_,_,_,_,_,_,_,_,sk,ord,hcert⟩ := hh _ _ hs'
    have hlog : 0 ≤ Real.log (2*(Fintype.card V:ℝ)) :=
      Real.log_nonneg (by
        have ht' : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast hV
        linarith)
    have hfac := Polylog.factor_pos h p
    have hu₀ : 0 ≤ 2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) :=
      by positivity
    obtain ⟨q,hq,hq'⟩ := B₀.verify A sk ho ord hg₀ hu₀ hcert
    let T₀ := J₀.result Z R.tables s
    have hy : result = some (some (T₀,q)) := by
      rw [heq,hs']
      change some ((T₀.verify (B₀.split.diagram.turn B₀.flip) B₀.sockets.vertex
        g₀ (Sum.inl ∘ A.inc) (Fintype.card X)).map fun a => (T₀,a)) = _
      exact congrArg some (Option.map_eq_some_iff.mpr ⟨q,hq,rfl⟩)
    exact ⟨T₀,q,hy,(B₀.propose_sound raw u x o r g₀ A.inc hg₀ hs w hy).2.2,hq'⟩

#print axioms Ports.propose_true
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
