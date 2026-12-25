import KiwiLean.R404.RingPositivePrices
import KiwiLean.R398.PeelBand
/-! # Charging the loss of a literal exterior edge to one of the removed ports

The configurations, walks and two banks are the genuine finite objects.
The charge only uses one witness walk; it does not treat the three edges
of the punctured network, or a separately conditioned event, as independent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

def EndpointCharge {I : Type*} (V : Set Site) (rho : I → Site → ℝ) (a b : ℝ)
    (P P' T : Set Site) : Prop :=
  ∀ x ∈ P, x ∉ P' → ∀ y ∈ T, y ∈ V → ∃ i, rho i x ≤ a ∧ b ≤ rho i y

theorem exterior_trim_iff {I : Type*} (Q : Quad) (C P T P' T' : Set Site)
    (rho : I → Site → ℝ) {a b : ℝ} (p : P' ⊆ P) (t : T' ⊆ T)
    (lp : EndpointCharge Q.sites rho a b P P' T)
    (rt : EndpointCharge Q.sites rho a b T T' P) {w : Config}
    (good : w ∉ ⋃ i, arm Q.sites (rho i) a b) :
    w ∈ exterior Q C P T ↔ w ∈ exterior Q C P' T' := by
  constructor
  · rintro ⟨x,hx,y,hy,walk⟩
    have path : Walk (openSites w ∩ Q.sites) x y := walk.mono fun _ hz => hz.1
    have px : x ∈ P' := by
      by_contra miss
      obtain ⟨i,lo,hi⟩ := lp x hx miss y hy path.target_mem.2
      exact good (mem_iUnion.mpr ⟨i,x,y,lo,hi,path⟩)
    have ty : y ∈ T' := by
      by_contra miss
      obtain ⟨i,lo,hi⟩ := rt y hy miss x hx path.symm.target_mem.2
      exact good (mem_iUnion.mpr ⟨i,y,x,lo,hi,path.symm⟩)
    exact ⟨x,px,y,ty,walk⟩
  rintro ⟨x,hx,y,hy,walk⟩
  exact ⟨x,p hx,y,t hy,walk⟩

/-- In particular, even a nonmonotone Boolean function of *all* these
edges changes only on the same union of exceptional tip arms. -/
theorem exterior_panel_trim {I J : Type*} (Q : Quad) (C : Set Site)
    (P T P' T' : J → Set Site) (rho : I → Site → ℝ) {a b : ℝ}
    (p : ∀ j, P' j ⊆ P j) (t : ∀ j, T' j ⊆ T j)
    (lp : ∀ j, EndpointCharge Q.sites rho a b (P j) (P' j) (T j))
    (rt : ∀ j, EndpointCharge Q.sites rho a b (T j) (T' j) (P j))
    (read : (J → Prop) → Prop) {w : Config} (good : w ∉ ⋃ i, arm Q.sites (rho i) a b) :
    read (fun j => w ∈ exterior Q C (P j) (T j)) ↔ read (fun j => w ∈ exterior Q C (P' j) (T' j)) :=
  iff_of_eq (congrArg read (funext fun j => propext (exterior_trim_iff Q C _ _ _ _ rho
    (p j) (t j) (lp j) (rt j) good)))

theorem conditioned_panel_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {G E F B : Set Ω} (agree : ∀ w ∉ B, w ∈ E ↔ w ∈ F) :
    |μ.real (G ∩ E) - μ.real (G ∩ F)| ≤ μ.real B := by
  have cmp (X Y : Set Ω) (h : ∀ w ∉ B, w ∈ X → w ∈ Y) :
      μ.real (G ∩ X) ≤ μ.real (G ∩ Y) + μ.real B := by
    refine (measureReal_mono (μ:=μ) (s₂:=G ∩ Y ∪ B) ?_).trans (measureReal_union_le ..)
    intro w hw
    by_cases b : w∈B
    · exact Or.inr b
    exact Or.inl ⟨hw.1,h w b hw.2⟩
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (cmp E F fun w b => (agree w b).mp),
    sub_le_iff_le_add'.mpr (cmp F E fun w b => (agree w b).mpr)⟩

#print axioms exterior_panel_trim
#print axioms conditioned_panel_error
end KiwiLean.R404.Triangular.RimRead
