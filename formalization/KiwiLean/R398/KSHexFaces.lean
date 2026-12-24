import KiwiLean.R398.KSHexLattice

/-!
# Consecutive incident hexagonal faces are neighbors

Any two sides incident at a dual vertex either share their midpoint
or belong to the same triangle. In the latter case all the incident
sites are among its three pairwise adjacent vertices.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def face (m : Mid) (b : Bool) := if b then face₁ m else face₀ m

def around (t : Tri) (x : Site) : Prop :=
  x = (if t.2 then t.1+east+north else t.1) ∨ x = t.1+east ∨ x = t.1+north

theorem around_side (t : Tri) (i : Fin 3) (b : Bool) : around t (face (sideAt t i) b) := by
  obtain ⟨p,h⟩ := t
  cases h <;> fin_cases i <;> cases b <;>
    simp [around,sideAt,sideShift,face,face₀,face₁,add_comm,add_left_comm]

theorem around_adjacent {t : Tri} {x y : Site} (hx : around t x) (hy : around t y) :
    x = y ∨ adjacent x y := by
  obtain ⟨p,h⟩ := t
  cases h <;> rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp [east,north,adjacent] <;> omega

theorem common_triangle {e f : RawEdge} (he : triAt e = triAt f) (b c : Bool) :
    face e.1 b = face f.1 c ∨ adjacent (face e.1 b) (face f.1 c) := by
  have x := around_side (triAt e) e.1.2 b
  have y := around_side (triAt f) f.1.2 c
  rw [sideAt_triAt,he] at x
  rw [sideAt_triAt] at y
  exact around_adjacent x y

theorem faces_step {V : Set Site} {e f : Edge V} {x : Vertex V}
    (hx : (graph V).Incident x e) (hf : (graph V).Incident x f) (b c : Bool) :
    face e.val.1 b = face f.val.1 c ∨ adjacent (face e.val.1 b) (face f.val.1 c) := by
  cases eq : x.val with
  | inl t =>
    exact common_triangle (((incident_at_tri eq).mp hx).trans ((incident_at_tri eq).mp hf).symm) b c
  | inr m =>
    have same := ((incident_at_mid eq).mp hx).trans ((incident_at_mid eq).mp hf).symm
    rw [same]
    exact common_triangle (e := f.val) rfl b c

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
