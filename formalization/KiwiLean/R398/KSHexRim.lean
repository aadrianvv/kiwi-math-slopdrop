import KiwiLean.R398.KSProbePatch
import KiwiLean.R398.KSHexFaces

/-!
# Connected hexagon perimeters in the literal half-edge graph

The six midpoints around a site give a cyclic chain of pairs sharing
triangle vertices. All of these paths are local to the same face,
including when some neighboring hexagons are outside the domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def rim (V S : Set Site) : Set (Vertex V) :=
  {v | ∃ e : Edge V, (graph V).Incident v e ∧ Active S e.val.1}

variable {V S : Set Site} {p q : Site} {m n : Mid}

theorem rim_near {v : Vertex V} (hv : v ∈ rim V S) {e : Edge V}
    (inc : (graph V).Incident v e) (b : Bool) :
    ∃ x ∈ S, x = face e.val.1 b ∨ adjacent x (face e.val.1 b) := by
  obtain ⟨f,hf,h|h⟩ := hv
  · exact ⟨_,h,faces_step hf inc false b⟩
  · exact ⟨_,h,faces_step hf inc true b⟩

theorem flag_active (hp : p ∈ V) (i : Fin 3) (b : Bool) : Active V (fromFace p i b) := by
  cases b
  · exact Or.inl (by rw [face₀_fromFace];exact hp)
  · exact Or.inr (by rw [face₁_fromFace];exact hp)

def flag (hp : p ∈ V) (i : Fin 3) (b : Bool) := middleVertex (flag_active hp i b)

theorem half_link (hm : Active V m) (inside : Active S m) (b : Bool) :
    PatchLink (graph V) (rim V S) (middleVertex hm) (left (half hm b)) := by
  have join : (graph V).Joins (half hm b) (middleVertex hm) (left (half hm b)) :=
    Or.inr ⟨rfl,right_half _ _⟩
  obtain ⟨h₁,h₂⟩ := (graph V).joins_incident join
  exact PatchLink.single ⟨_,h₁,inside⟩ join ⟨_,h₂,inside⟩

theorem flag_link (hp : p ∈ V) (hs : p ∈ S) {i j : Fin 3} {b c : Bool} (k : Bool)
    (eq : triAt (fromFace p i b,k) = triAt (fromFace p j c,k)) :
    PatchLink (graph V) (rim V S) (flag hp i b) (flag hp j c) := by
  have a := half_link (flag_active hp i b) (flag_active hs i b) k
  have z := half_link (flag_active hp j c) (flag_active hs j c) k
  have meet : left (half (flag_active hp i b) k) = left (half (flag_active hp j c) k) :=
    Subtype.ext (congrArg Sum.inl eq)
  rw [meet] at a
  exact a.trans z.symm

theorem flag_patch (hp : p ∈ V) (hs : p ∈ S) (i : Fin 3) (b : Bool) :
    PatchLink (graph V) (rim V S) (flag hp 0 false) (flag hp i b) := by
  have ab := flag_link hp hs (i := 0) (b := false) (j := 1) (c := false) false
    (by simp [triAt,fromFace])
  have bc := flag_link hp hs (i := 1) (b := false) (j := 2) (c := false) true
    (by simp [triAt,fromFace,sideShift])
  have cd := flag_link hp hs (i := 2) (b := false) (j := 0) (c := true) false
    (by simp [triAt,fromFace])
  have af := flag_link hp hs (i := 0) (b := false) (j := 2) (c := true) true
    (by simp [triAt,fromFace,sideShift])
  have fe := flag_link hp hs (i := 2) (b := true) (j := 1) (c := true) false
    (by simp [triAt,fromFace])
  cases b <;> fin_cases i
  · exact .refl ab.source
  · exact ab
  · exact ab.trans bc
  · exact (ab.trans bc).trans cd
  · exact af.trans fe
  · exact af

theorem flag_mid (hp : p ∈ V) (hs : p ∈ S) (hm : Active V m)
    (inc : face₀ m=p ∨ face₁ m=p) :
    PatchLink (graph V) (rim V S) (flag hp 0 false) (middleVertex hm) := by
  rcases inc with rfl|rfl
  · have eq : flag hp m.2 false = middleVertex hm :=
      Subtype.ext (congrArg Sum.inr (fromFace_face₀ m))
    rw [← eq]
    exact flag_patch hp hs _ _
  · have eq : flag hp m.2 true = middleVertex hm :=
      Subtype.ext (congrArg Sum.inr (fromFace_face₁ m))
    rw [← eq]
    exact flag_patch hp hs _ _

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
