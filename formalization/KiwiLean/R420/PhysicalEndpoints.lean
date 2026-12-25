import KiwiLean.R420.SimplexSeed
import KiwiLean.R420.PhysicalEndpointEnd
import KiwiLean.R420.CircuitPrimitiveIndices
import KiwiLean.R420.BaseSimplexEndpoint
import KiwiLean.R420.NongenericHR
import KiwiLean.R420.FigureInduction

/-! The concrete start (an actual physical simplex) and end (the actual
all-ones support of the given centered simplicial realization) of the
generic chamber campaign. All active coordinate types are preserved. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Origin Signature
set_option autoImplicit false
universe w
variable {V : Type w} [Fintype V] [DecidableEq V] [Nonempty V] {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

omit [Nonempty V] in
theorem good_seed (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (z : Centered θ) (s : V→ℝ) (positive : ∀ v,0<s v)
    (simple : ∀ a : DualPivot.Nodes H s,(DualPivot.active s a.val).card=d)
    (A : Finset V) (card : A.card=d+1)
    (contacts : ∀ v,v∈A ↔ DualPivot.Contact H s v)
    (one : ∀v,DualPivot.Contact H s v → s v=1) : GoodAt R s := by
  classical
  intro T _ _ _ f Δ chart tr pt
  have contactOne (i : T) : s (f i)=1 := one _ ((chart.1 _).mp ⟨i,rfl⟩)
  have sup : s∘f=(1:T→ℝ) := funext contactOne
  have eq : rowChart θ f s=rowOn θ f := by funext i j; simp [rowChart,rowOn,contactOne]
  obtain ⟨p,c,full⟩ := physical_frame_from_table R dim f Δ s (negative_row_center z)
    positive simple chart.1 chart.2
  rw [eq] at p c full
  have image : Finset.univ.image f=A := by
    ext v
    rw [contacts,← chart.1]
    simp
  have size : Fintype.card T=d+1 := by
    rw [← card,← image,Finset.card_image_of_injective _ f.injective,Finset.card_univ]
  have hr := simplex_HR p c full size
  have hard := hard_of_hr_trace tr pt hr
  rw [sup]
  exact (signed_predictions_iff Δ (rowOn θ f) 1 tr (Section.interpolate p c) pt.1
    (PositiveTrace.volume p c full pt) hard).mpr (hr tr pt)

theorem initial_goodAt (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (hd : 0<d) (z : Centered θ) (enough : d≤Fintype.card V) :
    ∃ s : V→ℝ, (∀ v,0<s v) ∧ (∀ a : DualPivot.Nodes H s,(DualPivot.active s a.val).card=d) ∧
      GoodAt R s := by
  obtain ⟨s,pos,simple,A,card,contacts,one⟩ := initial_physical_support R dim hd z enough
  exact ⟨s,pos,simple,good_seed R dim z s pos simple A card contacts one⟩

#print axioms initial_goodAt
end KiwiLean.R420.Wall
