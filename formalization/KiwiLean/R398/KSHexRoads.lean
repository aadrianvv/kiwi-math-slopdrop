import KiwiLean.R398.KSHexChartProbe
import KiwiLean.R398.KSHexCorridor

/-!
# Two deterministic routes in disjoint patches

The first is a probe connecting the comparison points. The other
pairs two fixed marks, and supplies an offset with literal zero bits
near the probe. No choice of a global exterior coloring is needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V S : Set Site} {p q : Site} {m n : Mid}

def goodEdge (U : Set Site) (e : Edge V) := ∃ i : Bool, face e.val.1 i ∈ V ∩ U

theorem Active.some_face (act : Active V m) : ∃ i : Bool, face m i ∈ V := by
  rcases act with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

def Roads {V : Set Site} (S : Set (Vertex V)) (x y : Vertex V) (near far : Site → Prop) : Prop :=
  ∃ (good : Edge V → Prop) (es : List (Edge V)),
    Corridor S (fun v => v=x ∨ v=y) near far good ∧ Route (graph V) x y es ∧
    ∀ e, good e → routeWire es e = 0

theorem roads_of_probes {x y : Vertex V} (Q : Probe (graph V) x y)
    {A : Set (Vertex V)} {near far : Site → Prop} {U : Set Site}
    (start : ∀ v ∈ A, ∀ x ∈ V, Touches v x → near x)
    (stop : ∀ v ∈ Q.sites, ∀ x ∈ V, Touches v x → x ∉ U)
    (sub : ∀ p, near p → p ∈ U)
    (sep : ∀ p ∈ V, ¬ far p → ∀ q ∈ V, p=q ∨ adjacent p q → q ∈ U) :
    Roads A x y near far := by
  have bad (v : Vertex V) (hv : v ∈ Q.sites) (e : Edge V)
      (inc : (graph V).Incident v e) : ¬goodEdge U e := by
    rintro ⟨i,hi,hu⟩
    exact stop v hv _ hi ⟨e,inc,i,rfl⟩ hu
  refine ⟨goodEdge U,Q.edges,⟨?_,?_,?_,?_⟩,Q.route,?_⟩
  · intro v hv e inc
    obtain ⟨i,hi⟩ := Active.some_face e.property
    exact ⟨i,hi,sub _ (start v hv _ hi ⟨e,inc,i,rfl⟩)⟩
  · exact fun v hv e inc i hi => start v hv _ hi ⟨e,inc,i,rfl⟩
  · rintro _ (rfl|rfl)
    · exact bad _ Q.start
    · exact bad _ Q.stop
  · intro v e f he hf off i hi
    by_contra close
    obtain ⟨j,hj⟩ := Active.some_face f.property
    exact off ⟨j,hj,sep _ hi close _ hj (faces_step he hf i j)⟩
  intro e good
  apply routeWire_zero_of_notMem
  intro mem
  exact bad _ (Q.inside e mem).1 e (Or.inl rfl) good

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
