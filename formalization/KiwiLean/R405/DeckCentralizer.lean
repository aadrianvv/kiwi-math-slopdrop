import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Homotopy.Lifting

/-! # Near-identity lifts eventually commute with every specified deck map
Only convergence at two points is needed: both candidate values over the same
base point eventually belong to a single injective sheet. This does not assume
inverse convergence, normalizer convergence, compact-open discreteness, or any
classification of plane or disk automorphisms. -/
namespace KiwiLean.R405
open Set Filter Function Topology

theorem near_identity_lifts_commute {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] {p:E→X} (hp:IsCoveringMap p) (L:Filter I)
    (F:I→E→E) (f:I→X→X) (hF:∀n,Continuous (F n)) (hπ:∀n z,p (F n z)=f n (p z))
    (D:deck p) (x:E) (hx:Tendsto (fun n => F n x) L (𝓝 x))
    (hDx:Tendsto (fun n => F n ((D:E≃ₜE) x)) L (𝓝 ((D:E≃ₜE) x))) :
    ∀ᶠ n in L,∀z:E,F n ((D:E≃ₜE) z)=(D:E≃ₜE) (F n z) := by
  let d : E ≃ₜ E := D
  have ep (z:E) : p (d z)=p z := congrFun D.2 z
  have H (n:I) : p ∘ (F n ∘ d)=p ∘ (d ∘ F n) := funext fun z => by
    change p (F n (d z))=p (d (F n z))
    rw [hπ,ep,ep,hπ]
  obtain ⟨e,he,eq⟩ := hp.isLocalHomeomorph (d x)
  have heN := e.open_source.mem_nhds he
  filter_upwards [hDx.eventually heN, (d.continuous.continuousAt.tendsto.comp hx).eventually heN]
    with n h₁ h₂
  have hbase : F n (d x)=d (F n x) := e.injOn h₁ h₂ <| by
    have H' := congrFun (H n) x
    change p (F n (d x))=p (d (F n x)) at H'
    simpa only [←eq] using H'
  exact congrFun (hp.eq_of_comp_eq ((hF n).comp d.continuous) (d.continuous.comp (hF n))
    (H n) x hbase)

/-- One common tail works simultaneously for the two deck tests that detect a
noncyclic disk quotient. For arithmetic this is considerably weaker than
uniformly trivializing *every* deck map, which would generally be false. -/
theorem near_identity_lifts_commute_pair {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] {p:E→X} (hp:IsCoveringMap p) (L:Filter I)
    (F:I→E→E) (f:I→X→X) (hF:∀n,Continuous (F n)) (hπ:∀n z,p (F n z)=f n (p z))
    (D₁ D₂:deck p) (x:E) (hc:∀z,Tendsto (fun n => F n z) L (𝓝 z)) :
    ∀ᶠ n in L,(∀z:E,F n ((D₁:E≃ₜE) z)=(D₁:E≃ₜE) (F n z)) ∧
      (∀z:E,F n ((D₂:E≃ₜE) z)=(D₂:E≃ₜE) (F n z)) :=
  (near_identity_lifts_commute hp L F f hF hπ D₁ x (hc x) (hc _)).and
    (near_identity_lifts_commute hp L F f hF hπ D₂ x (hc x) (hc _))

#print axioms near_identity_lifts_commute_pair
end KiwiLean.R405
