import KiwiLean.R404.Dec24EmbeddedHardGuard
import KiwiLean.R404.Dec24PhysicalRestrictionGraph
/-! Closure of the actual pairs of full embedded-square and native global-
chart records, not arbitrary independently chosen marginals. They use the
same underlying coloured set; no extension theorem or requirement that the
full strict order be inherited on native charts appears in this result. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace GPSHereditary
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
variable (R : EmbeddedTest X → EmbeddedTest X → Prop)
def embeddedPhysicalRecords : Set (State R × CanonicalState X) :=
  {z | ∃ V : Set X, (∀ F, F ∈ z.1.crossed ↔ embeddedCrossed V F) ∧ (∀ q, q ∈ z.2.crossed ↔ crossed V q)}

theorem exact_closed_embedded_read {x : State R × CanonicalState X} (hx : x ∈ closure (embeddedPhysicalRecords R))
    (q : Quad X) : q ∈ x.2.crossed ↔ embeddedTest q ∈ x.1.crossed := by
  apply closure_physical_reads embeddedTest continuous_embeddedTest (embeddedPhysicalRecords R) _ _ hx q
  · rintro ⟨a,b⟩ ⟨V,full,native⟩ t ht
    exact (full _).mpr ((embeddedCrossed_chart V t).mpr ((native t).mp ht))
  · intro easy hard h
    refine ⟨{F | hardGuard easy F},isOpen_hardGuard _,hardGuard_chart h,?_⟩
    rintro ⟨a,b⟩ ⟨V,full,native⟩ ⟨F,near,c⟩
    exact (native _).mpr (hardGuard_pull near ((full F).mp c))

theorem embedded_restriction_injective : Function.Injective
    (fun z : closure (embeddedPhysicalRecords R) => z.val.1) := by
  intro a b eq
  change a.val.1 = b.val.1 at eq
  apply Subtype.ext
  apply Prod.ext eq
  apply State.ext_crossed
  ext q
  exact (exact_closed_embedded_read R a.2 q).trans
    ((show embeddedTest q ∈ a.val.1.crossed ↔ embeddedTest q ∈ b.val.1.crossed by rw [eq]).trans
      (exact_closed_embedded_read R b.2 q).symm)

#print axioms exact_closed_embedded_read
#print axioms embedded_restriction_injective
end KiwiLean.R404.GPSQuad
