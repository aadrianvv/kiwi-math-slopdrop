import KiwiLean.R412.SearchLocalComparison
import KiwiLean.R412.TrackShield
import KiwiLean.R412.CollarEnds

/-! Transport the actual geometric graph walks, pin ties and two-sided
collar checks to the prepared LP input. No new stops, walk families or
assumptions on the optimum are introduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.LocalComparison
open Adaptive Markers
variable {X J K I F E B C L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
  [Fintype E] [Fintype X] [Fintype J] [Fintype K] [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
  {R : Scheme X J I B L E} {A : Scheme X K F C M E} {i : C ≃ B} {j : L ≃ M}
  (G : LocalComparison R A i j)
private def switchWalk {g t : SimpleGraph X} {a b c d : X} (hg : g=t) (ha : a=c) (hb : b=d)
    (w : t.Walk c d) : g.Walk a b := by subst g; subst a; subst b; exact w

omit [Fintype X] in
private theorem walk_length {g t : SimpleGraph X} {a b c d : X} (hg : g=t) (ha : a=c) (hb : b=d)
    (w : t.Walk c d) : (switchWalk hg ha hb w).length=w.length := by subst g; subst a; subst b; rfl

omit [Fintype X] in
private theorem walk_support {g t : SimpleGraph X} {a b c d : X} (hg : g=t) (ha : a=c) (hb : b=d)
    (w : t.Walk c d) : (switchWalk hg ha hb w).support=w.support := by subst g; subst a; subst b; rfl

def tracks (V : A.Tracks) : R.Tracks where
  walk e := switchWalk G.graph (G.read e).left (G.read e).right (V.walk e)
  m e := by rw [walk_length,(G.read e).radial,(G.read e).right]; exact V.m e
  supported e x h := by rw [walk_support] at h; rw [G.support]; exact V.supported e x h
  cover x := by
    obtain ⟨e,he,z,hz,hb⟩ := V.cover x
    exact ⟨e,(G.chart.incident_at x e).mpr he,z,by rwa [walk_support],by rwa [G.graph,G.unit]⟩
  start c e h := by
    obtain ⟨d,rfl⟩ := i.surjective c
    rw [G.chart.short] at h
    obtain ⟨ha,hb⟩ := V.start d e h
    rw [(G.read e).left,G.chart.tag,hb]
    exact ⟨(G.aux _).mpr ha,rfl⟩
  cluster x y hx hy he := by
    rw [G.chart.tag,G.chart.tag,i.injective.eq_iff] at he
    rw [G.graph,G.unit]
    exact V.cluster x y ((G.aux x).mp hx) ((G.aux y).mp hy) he

include G

/-- Retain actual site membership in each transported graph walk.
No hypothesis about equality of the lengths of unrelated sampling lists is
needed: it suffices to identify each physical sample on its decoded edge. -/
def anchors (V : A.Tracks) (U : V.Anchors) (u : J ≃ R.Slots)
    (placed : ∀ a,R.anchor a=R.atSlot (u a))
    (sites : ∀ e f,∃ k,(R.ruler e).site f=(A.ruler e).site k) : (G.tracks V).Anchors where
  index := u
  placed := placed
  belongs e f := by
    obtain ⟨k,hk⟩ := sites e f
    change (R.ruler e).site f ∈ (switchWalk G.graph (G.read e).left (G.read e).right (V.walk e)).support
    rw [walk_support,hk]; exact U.belongs e k

theorem remote (l : L) (x : X) : R.remote l x ↔ A.remote (j l) x := by
  simp only [Scheme.remote,G.unit,G.chart.gate,(G.read _).radial]
  rw [G.chart.long]

theorem pins (V : A.Pins) : R.Pins where
  gate l := (G.aux _).mpr (G.chart.gate l ▸ V.gate (j l))
  tie l x h hr := by
    rw [G.chart.src,G.chart.tag,i.injective.eq_iff] at h
    exact (G.chart.pinned_iff G.read l x).mpr (V.tie (j l) x h ((G.remote l x).mp hr))

theorem collars (V : A.Collars) : R.Collars := by
  intro x y h hn l hp
  have rad : R.radius=A.radius := by simp only [radius,G.depth,G.unit]
  rw [G.graph,rad] at h
  simp only [G.chart.tag,ne_eq,i.injective.eq_iff] at hn
  have H := V x y h hn (j l) ((G.chart.path x y (.single l)).mp hp)
  exact ⟨(G.remote l x).mpr H.1,(G.remote (R.atlas.rev l) x).mpr ((G.chart.rev l).symm ▸ H.2)⟩

theorem exterior (V : A.Exterior) : R.Exterior := by
  intro x y h hn a ha
  have rad : R.radius=A.radius := by simp only [radius,G.depth,G.unit]
  simp only [G.chart.tag,ne_eq,i.injective.eq_iff] at hn
  rw [rad,G.graph]
  exact V x y (G.graph ▸ h) hn a ((G.aux a).mp ha)

#print axioms tracks
#print axioms pins
#print axioms collars
end KiwiLean.R412.Routing.Scheme.LocalComparison
