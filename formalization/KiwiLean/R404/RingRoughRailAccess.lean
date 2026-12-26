import KiwiLean.R404.RingRoughRailLeaf

/-! A countable family of terminal observations suffices for each
query. The implication is uniform over all couplings of the fields. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Reads (G : ℕ → ℝ → Config) (E : Signal) :=
  eventCauchy uniform (fun n => G n ⁻¹' E n)

def Accessible (E : Signal) :=
  ∃ S : Set Signal, S.Countable ∧ (∀ D ∈ S, Leaf D) ∧
    ∀ G, (∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) →
      (∀ D ∈ S, Reads G D) → Reads G E

namespace Accessible
variable {E F : Signal}

theorem leaf (h : Leaf E) : Accessible E := by
  refine ⟨{E},countable_singleton _,?_,fun _ _ read => read E rfl⟩
  rintro _ rfl
  exact h

theorem swap (h : Accessible E) : Accessible (switched E) := by
  obtain ⟨S,ct,leaf,pass⟩ := h
  refine ⟨switched '' S,ct.image _,?_,?_⟩
  · rintro _ ⟨D,d,rfl⟩
    exact (leaf D d).swap
  intro G law haveAll
  exact pass (fun n => swapField ∘ G n)
    (fun n => (measurePreserving_orientConfig true false critical).comp (law n))
    (fun D hd => haveAll (switched D) ⟨D,hd,rfl⟩)

theorem neg (h : Accessible E) : Accessible (fun n => (E n)ᶜ) := by
  obtain ⟨S,ct,leaf,pass⟩ := h
  refine ⟨S,ct,leaf,?_⟩
  intro G law haveAll ε ep
  have eq (m n : ℕ) :
      errors (G m ⁻¹' (E m)ᶜ) (G n ⁻¹' (E n)ᶜ) = errors (G m ⁻¹' E m) (G n ⁻¹' E n) := by
    ext
    simp only [errors,Set.mem_union,Set.mem_sdiff,mem_preimage,mem_compl_iff]
    tauto
  simp only [eq]
  exact pass G law haveAll ε ep

theorem congr (eq : E =ᶠ[atTop] F) (h : Accessible F) : Accessible E := by
  obtain ⟨S,ct,leaf,pass⟩ := h
  refine ⟨S,ct,leaf,?_⟩
  intro G law haveAll
  exact eventCauchy_congr (eq.mono fun n e => congrArg (fun s => G n ⁻¹' s) e)
    (pass G law haveAll)

theorem assemble {ι : Type} [Countable ι] {f : ι → Signal}
    (each : ∀ i, Accessible (f i))
    (step : ∀ G, (∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) →
      (∀ i, Reads G (f i)) → Reads G E) : Accessible E := by
  choose S ct leaf pass using each
  refine ⟨⋃ i, S i,countable_iUnion ct,?_,?_⟩
  · intro D d
    obtain ⟨i,h⟩ := mem_iUnion.mp d
    exact leaf i D h
  intro G law haveAll
  exact step G law (fun i => pass i G law (fun D hd => haveAll D (mem_iUnion.mpr ⟨i,hd⟩)))

#print axioms swap
#print axioms assemble
end Accessible
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
