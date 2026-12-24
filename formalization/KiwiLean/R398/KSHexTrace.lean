import KiwiLean.R398.KSHexTile
import KiwiLean.R398.KSChartTrace

/-!
# Disjoint graph walks give disjoint paths on the closed disk

For each set of vertices include those vertices and all physical
half-edges induced by them. Two such drawings can only meet when
their original vertex sets meet.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V : Set Site} {x y u v : Vertex V} {e : Edge V}
variable {S T : Set (Vertex V)}

def drawing (S : Set (Vertex V)) : Set ℂ :=
  actual '' S ∪ {z | ∃ e : Edge V, left e ∈ S ∧ right e ∈ S ∧ z ∈ stroke (left e) (right e)}

theorem drawing_sub (S : Set (Vertex V)) : drawing S ⊆ closure (tileRegion V) := by
  rintro z (⟨a,_,rfl⟩|⟨f,_,_,hz⟩)
  · exact actual_mem a
  exact stroke_mem f hz

theorem actual_drawing : actual x ∈ drawing S ↔ x ∈ S := by
  constructor
  · rintro (⟨a,ha,eq⟩|⟨f,la,ra,hx⟩)
    · exact actual_injective V eq ▸ ha
    rcases (actual_on_stroke (e := f) (Or.inl ⟨rfl,rfl⟩)).mp hx with rfl|rfl
    · exact la
    exact ra
  intro hx
  exact Or.inl ⟨x,hx,rfl⟩

theorem stroke_drawn (j : (graph V).Joins e x y) (hx : x ∈ S) (hy : y ∈ S) :
    stroke x y ⊆ drawing S := by
  intro z hz
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨e,hx,hy,hz⟩
  rw [stroke_symm] at hz
  exact Or.inr ⟨e,hy,hx,hz⟩

theorem drawing_disjoint (off : Disjoint S T) : Disjoint (drawing S) (drawing T) := by
  apply Set.disjoint_left.mpr
  rintro z hz hw
  rcases hz with ⟨a,ha,rfl⟩|⟨e,le,re,hz⟩
  · exact Set.disjoint_left.mp off ha (actual_drawing.mp hw)
  rcases hw with ⟨a,ha,rfl⟩|⟨f,lf,rf,hw⟩
  · exact Set.disjoint_left.mp off (actual_drawing.mp (Or.inr ⟨e,le,re,hz⟩)) ha
  have je : (graph V).Joins e (left e) (right e) := Or.inl ⟨rfl,rfl⟩
  have jf : (graph V).Joins f (left f) (right f) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨p,hp,hq⟩ := stroke_contact je jf ⟨z,hz,hw⟩
  refine Set.disjoint_left.mp off (show p ∈ S from ?_) ?_
  · rcases hp with rfl|eq
    · exact le
    rwa [mem_singleton_iff.mp eq]
  rcases hq with rfl|eq
  · exact lf
  rwa [mem_singleton_iff.mp eq]

theorem selected_joined {σ : Edge V → ZMod 2} (p : ((graph V).selected σ).Walk x y)
    (hs : ∀ a ∈ p.support, a ∈ S) : JoinedIn (drawing S) (actual x) (actual y) := by
  induction p with
  | nil => exact JoinedIn.refl (actual_drawing.mpr (hs _ (by simp)))
  | @cons a v b ad p ih =>
    obtain ⟨e,j,_⟩ := ad
    have vx : v ∈ S := hs _ (List.mem_cons_of_mem _ p.start_mem_support)
    have sub := stroke_drawn j (hs a (by simp)) vx
    rw [stroke_formula] at sub
    exact (JoinedIn.ofLine (f := linearStep (actual a) (actual v))
      (by unfold linearStep;fun_prop) (step_zero _ _) (step_one _ _) sub).trans
      (ih (fun _ hm => hs _ (List.mem_cons_of_mem _ hm)))

theorem trace_disjoint (D : Pointed V) {σ ρ : Edge V → ZMod 2} (off : Disjoint S T)
    (p : ((graph V).selected σ).Walk x y) (q : ((graph V).selected ρ).Walk u v)
    (hs : ∀ a ∈ p.support, a ∈ S) (ht : ∀ a ∈ q.support, a ∈ T) :
    TracePair (D.relative (actual x)) (D.relative (actual y))
      (D.relative (actual u)) (D.relative (actual v)) :=
  chart_trace D (drawing_sub _) (drawing_sub _) (drawing_disjoint off)
    (selected_joined p hs) (selected_joined q ht)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
