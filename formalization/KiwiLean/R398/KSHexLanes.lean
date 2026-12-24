import KiwiLean.R398.KSHexFaces
import KiwiLean.R398.KSHexProbability

/-! # Exact monochromatic lanes alongside a half-edge route
Two consecutive honeycomb half-edges share either a side midpoint or
an elementary triangle. A local bichromatic interface therefore carries
an ordinary nearest-neighbor walk in either prescribed color, on every
portion where the chosen side stays in the original site domain. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def laneChoice (C : Site → ZMod 2) (color : ZMod 2) (m : Mid) : Bool :=
  if C (face₀ m)=color then false else true

def laneSite (C : Site → ZMod 2) (color : ZMod 2) (m : Mid) : Site :=
  face m (laneChoice C color m)

def Lane (V : Set Site) (C : Site → ZMod 2) (color : ZMod 2) : Set Site :=
  V ∩ {x | C x=color}

theorem laneSite_color (C : Site → ZMod 2) (b : ZMod 2) (m : Mid)
    (colored : C (face₀ m)+C (face₁ m)=1) : C (laneSite C b m)=b := by
  by_cases a : C (face₀ m)=b
  · simp [laneSite,laneChoice,a,face]
  · have ne : C (face₁ m)≠C (face₀ m) := by
      intro eq
      rw [eq,ZModModule.add_self] at colored
      exact zero_ne_one colored
    have same : C (face₁ m)=b := by
      rcases HalfGraph.bit_cases b with hb|hb <;>
        rcases HalfGraph.bit_cases (C (face₀ m)) with ha|ha <;>
        rcases HalfGraph.bit_cases (C (face₁ m)) with hq|hq <;>
        simp_all
    simp [laneSite,laneChoice,a,face,same]

theorem laneSite_inside_of_two {V : Set Site} (C : Site → ZMod 2) (b : ZMod 2) (m : Mid)
    (inside₀ : face₀ m∈V) (inside₁ : face₁ m∈V) : laneSite C b m∈V := by
  cases h : laneChoice C b m <;> simp [laneSite,h,face,inside₀,inside₁]

theorem laneSite_inside_of_fixed {V : Set Site} (C : Site → ZMod 2) (b : ZMod 2) (m : Mid)
    (colored : C (face₀ m)+C (face₁ m)=1)
    (opposite : ∀ x∉V, C x≠b) : laneSite C b m∈V := by
  by_contra off
  exact opposite _ off (laneSite_color C b m colored)

theorem lane_step {V : Set Site} (C : Site → ZMod 2) (b : ZMod 2)
    {e f : Edge V} {x : Vertex V}
    (h₀ : (graph V).Incident x e) (h₁ : (graph V).Incident x f)
    (eInside : laneSite C b e.val.1 ∈ Lane V C b) (fInside : laneSite C b f.val.1 ∈ Lane V C b) :
    Walk (Lane V C b) (laneSite C b e.val.1) (laneSite C b f.val.1) := by
  let a := laneChoice C b e.val.1
  let c := laneChoice C b f.val.1
  rcases faces_step h₀ h₁ a c with eq|adj
  · change laneSite C b e.val.1=laneSite C b f.val.1 at eq
    rw [eq]
    exact Walk.refl fInside
  · exact (Walk.refl eInside).tail adj fInside

theorem route_incident_head {V : Set Site} {x y : Vertex V} {e : Edge V} {p : List (Edge V)}
    (route : Route (graph V) x y (e::p)) : (graph V).Incident x e := by
  cases route with
  | cons link _ => exact ((graph V).joins_incident link).1

theorem lane_walk_of_route {V : Set Site} (C : Site → ZMod 2) (b : ZMod 2)
    {x y : Vertex V} {p : List (Edge V)} (route : Route (graph V) x y p)
    {e f : Edge V} (first : p.head?=some e) (last : p.getLast?=some f)
    (colors : ∀ q ∈ p, C (face₀ q.val.1)+C (face₁ q.val.1)=1)
    (inside : ∀ q ∈ p, laneSite C b q.val.1 ∈ V) :
    Walk (Lane V C b) (laneSite C b e.val.1) (laneSite C b f.val.1) := by
  induction route generalizing e f with
  | nil => simp at first
  | @cons x z y q rest step tail ih =>
    have eq : q=e := Option.some.inj first
    subst e
    have qMem : laneSite C b q.val.1 ∈ Lane V C b :=
      ⟨inside q (by simp),laneSite_color C b _ (colors q (by simp))⟩
    cases rest with
    | nil =>
      have qf : q=f := Option.some.inj last
      rw [← qf]
      exact Walk.refl qMem
    | cons r rs =>
      have rMem : laneSite C b r.val.1 ∈ Lane V C b :=
        ⟨inside r (by simp),laneSite_color C b _ (colors r (by simp))⟩
      have next := lane_step C b ((graph V).joins_incident step).2
        (route_incident_head tail) qMem rMem
      have endSame : (r::rs).getLast?=some f := by simpa using last
      exact next.trans (ih rfl endSame (fun p hp => colors p (List.mem_cons_of_mem _ hp))
        (fun p hp => inside p (List.mem_cons_of_mem _ hp)))

theorem lane_walk_interior {V : Set Site} (χ : V → ZMod 2) (b : ZMod 2)
    {x y : Vertex V} {p : List (Edge V)} (route : Route (graph V) x y p)
    {e f : Edge V} (first : p.head?=some e) (last : p.getLast?=some f)
    (bits : ∀ q ∈ p, colorDiff χ q=1)
    (inside : ∀ q ∈ p, face₀ q.val.1∈V ∧ face₁ q.val.1∈V) :
    Walk (Lane V (extColors χ) b) (laneSite (extColors χ) b e.val.1)
      (laneSite (extColors χ) b f.val.1) :=
  lane_walk_of_route _ _ route first last bits
    (fun q hq => laneSite_inside_of_two _ _ _ (inside q hq).1 (inside q hq).2)

#print axioms laneSite_color
#print axioms lane_walk_of_route
#print axioms lane_walk_interior

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
