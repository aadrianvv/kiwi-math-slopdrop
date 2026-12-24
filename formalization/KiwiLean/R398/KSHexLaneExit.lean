import KiwiLean.R398.KSHexLanes

/-! # A detected interface gives an actual monochromatic arm to the patch edge
Explore a selected half-edge route starting at a probe vertex. Stop
on the first edge outside the permitted patch. The preceding lane walk
has only good edges and its last tile touches this bad edge through
the same half-edge vertex. No hypothetical interface law is assumed. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def LaneExit {V : Set Site} (σ : Edge V → ZMod 2) (C : Site → ZMod 2) (b : ZMod 2)
    (Good : Edge V → Prop) (source : Site) : Prop :=
  ∃ (x : Vertex V) (e f : Edge V),
    (graph V).Incident x e ∧ (graph V).Incident x f ∧ Good e ∧ ¬ Good f ∧
      σ e=1 ∧ σ f=1 ∧ Walk (Lane V C b) source (laneSite C b e.val.1)

theorem lane_exit_push {V : Set Site} {σ : Edge V → ZMod 2} {C : Site → ZMod 2} {b : ZMod 2}
    {Good : Edge V → Prop} {x y : Site} (p : Walk (Lane V C b) x y)
    (q : LaneExit σ C b Good y) : LaneExit σ C b Good x := by
  obtain ⟨w,e,f,h₀,h₁,h₂,h₃,h₄,h₅,L⟩ := q
  exact ⟨w,e,f,h₀,h₁,h₂,h₃,h₄,h₅,p.trans L⟩

theorem selected_walk_lane_exit {V : Set Site} (σ : Edge V → ZMod 2)
    (C : Site → ZMod 2) (b : ZMod 2) (Good : Edge V → Prop)
    (colors : ∀ e, Good e → σ e=1 → C (face₀ e.val.1)+C (face₁ e.val.1)=1)
    (inside : ∀ e, Good e → σ e=1 → laneSite C b e.val.1∈V)
    {x y : Vertex V} (walk : ((graph V).selected σ).Walk x y)
    (stop : ∀ f, (graph V).Incident y f → ¬Good f)
    {initial : Edge V} (h₀ : (graph V).Incident x initial) (h₁ : Good initial) (h₂ : σ initial=1) :
    LaneExit σ C b Good (laneSite C b initial.val.1) := by
  induction walk generalizing initial with
  | nil => exact (stop initial h₀ h₁).elim
  | @cons x z y adj p ih =>
    obtain ⟨f,link,on⟩ := adj
    obtain ⟨i₀,i₁⟩ := (graph V).joins_incident link
    have m₀ : laneSite C b initial.val.1 ∈ Lane V C b :=
      ⟨inside initial h₁ h₂,laneSite_color C b _ (colors initial h₁ h₂)⟩
    by_cases gf : Good f
    · have m₁ : laneSite C b f.val.1 ∈ Lane V C b :=
        ⟨inside f gf on,laneSite_color C b _ (colors f gf on)⟩
      exact lane_exit_push (lane_step C b h₀ i₀ m₀ m₁) (ih stop i₁ gf on)
    · exact ⟨x,initial,f,h₀,i₀,h₁,gf,h₂,on,Walk.refl m₀⟩

theorem interfaceHit_lane_exit {V : Set Site} {σ : Edge V → ZMod 2} {u : Vertex V} {A : Set (Vertex V)}
    (hit : InterfaceHit (graph V) σ u A) (outside : u∉A)
    (C : Site → ZMod 2) (b : ZMod 2) (Good : Edge V → Prop)
    (atProbe : ∀ x∈A, ∀ e, (graph V).Incident x e → Good e)
    (outsidePatch : ∀ f, (graph V).Incident u f → ¬ Good f)
    (colors : ∀ e, Good e → σ e=1 → C (face₀ e.val.1)+C (face₁ e.val.1)=1)
    (inside : ∀ e, Good e → σ e=1 → laneSite C b e.val.1∈V) :
    ∃ x ∈ A, ∃ e : Edge V, (graph V).Incident x e ∧ Good e ∧ σ e=1 ∧
      LaneExit σ C b Good (laneSite C b e.val.1) := by
  obtain ⟨x,hx,p⟩ := hit
  obtain ⟨w⟩ := p.symm
  cases w with
  | nil => exact (outside hx).elim
  | @cons _ z _ adj rest =>
    obtain ⟨e,link,selected⟩ := adj
    have i := ((graph V).joins_incident link).1
    have h := atProbe x hx e i
    exact ⟨x,hx,e,i,h,selected,
      selected_walk_lane_exit σ C b Good colors inside (.cons ⟨e,link,selected⟩ rest) outsidePatch i h selected⟩

theorem interfaceHit_offset_white {V : Set Site} {χ : V → ZMod 2} (offset : Edge V → ZMod 2)
    {u : Vertex V} {A : Set (Vertex V)}
    (hit : InterfaceHit (graph V) (colorDiff χ+offset) u A) (outside : u∉A)
    (Good : Edge V → Prop) (atProbe : ∀ x∈A, ∀ e, (graph V).Incident x e → Good e)
    (outsidePatch : ∀ f, (graph V).Incident u f → ¬ Good f)
    (noOffset : ∀ e, Good e → offset e=0) :
    ∃ x ∈ A, ∃ e : Edge V, (graph V).Incident x e ∧ Good e ∧ (colorDiff χ+offset) e=1 ∧
      LaneExit (colorDiff χ+offset) (extColors χ) 1 Good (laneSite (extColors χ) 1 e.val.1) := by
  have colors (e : Edge V) (h : Good e) (on : (colorDiff χ + offset) e=1) :
      extColors χ (face₀ e.val.1)+extColors χ (face₁ e.val.1)=1 := by
    simpa [colorDiff,noOffset e h] using on
  refine interfaceHit_lane_exit hit outside (extColors χ) 1 Good atProbe outsidePatch colors ?_
  exact fun e h on => laneSite_inside_of_fixed _ _ _ (colors e h on)
    (fun s off => by rw [extColors_outside _ off]; exact zero_ne_one)

#print axioms selected_walk_lane_exit
#print axioms interfaceHit_offset_white

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
