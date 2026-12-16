import KiwiLean.R398.KSHexParity
import KiwiLean.R398.KSStar
import KiwiLean.R398.PeelMidpoint

/-! # Exact physical meaning of the honeycomb midpoints
Their coordinates are the actual adjacent-center midpoints used in
the discrete quad. There are no duplicate active sites or mid-edges. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def point (m : Mid) : ℂ := middle (face₀ m) (face₁ m)

theorem faces_adjacent (m : Mid) : adjacent (face₀ m) (face₁ m) := by
  obtain ⟨⟨i,j⟩,k⟩ := m
  fin_cases k <;> norm_num [face₀,face₁,east,north,adjacent]
  omega

theorem mid_face_pair_eq {m n : Mid}
    (h : (face₀ m=face₀ n ∧ face₁ m=face₁ n) ∨ (face₀ m=face₁ n ∧ face₁ m=face₀ n)) :
    m=n := by
  obtain ⟨⟨i,j⟩,a⟩ := m
  obtain ⟨⟨k,l⟩,b⟩ := n
  fin_cases a <;> fin_cases b <;> simp [face₀,face₁,east,north] at h ⊢ <;> omega

theorem point_injective : Function.Injective point := by
  intro m n eq
  have a : point m ∈ tile (face₀ n) := by
    rw [eq]
    exact middle_tile (faces_adjacent n)
  have b : point m ∈ tile (face₁ n) := by
    rw [eq]
    rw [point,middle_swap]
    exact middle_tile (adjacent_symm (faces_adjacent n))
  have a' := middle_only (faces_adjacent m) a
  have b' := middle_only (faces_adjacent m) b
  have ne : face₀ n≠face₁ n := by
    intro same
    have e := faces_adjacent n
    rw [same] at e
    simp [adjacent] at e
  apply mid_face_pair_eq
  rcases a' with a'|a' <;> rcases b' with b'|b'
  · exact (ne (a'.trans b'.symm)).elim
  · exact Or.inl ⟨a'.symm,b'.symm⟩
  · exact Or.inr ⟨b'.symm,a'.symm⟩
  · exact (ne (a'.trans b'.symm)).elim

theorem midpoint_realized {x y : Site} (e : adjacent x y) :
    ∃ m : Mid, point m = middle x y ∧
      ((face₀ m=x ∧ face₁ m=y) ∨ (face₀ m=y ∧ face₁ m=x)) := by
  obtain ⟨m,h|h⟩ := adjacent_faces e
  · exact ⟨m,by rw [point,h.1,h.2],Or.inl h⟩
  · exact ⟨m,by rw [point,h.1,h.2,middle_swap],Or.inr h⟩

theorem middleVertex_inj {V : Set Site} {m n : Mid} {a : Active V m} {b : Active V n}
    (h : middleVertex a=middleVertex b) : m=n := by
  have h' := congrArg Subtype.val h
  change Sum.inr m = Sum.inr n at h'
  exact Sum.inr.inj h'

theorem side_tri_vertices {V : Set Site} {t : Tri} (h : ∀ i, Active V (sideAt t i))
    (i j : Fin 3) : left (half (h i) t.2) = left (half (h j) t.2) := by
  apply Subtype.ext
  change Sum.inl (triAt (sideAt t i,t.2)) = Sum.inl (triAt (sideAt t j,t.2))
  rw [triAt_sideAt,triAt_sideAt]

def ccw (i : Fin 3) : Fin 3 := ![0,2,1] i

theorem ccw_inv (i : Fin 3) : ccw (ccw i)=i := by fin_cases i <;> rfl

theorem ccw_injective : Function.Injective ccw :=
  Function.LeftInverse.injective ccw_inv

def star {V : Set Site} (t : Tri) (h : ∀ i, Active V (sideAt t i)) :
    Star (graph V) (left (half (h 0) t.2)) (fun i => middleVertex (h (ccw i))) where
  wire := fun i => half (h (ccw i)) t.2
  wire_injective := by
    intro i j eq
    exact ccw_injective (congrArg (fun e => e.val.1.2) eq)
  joins := fun i => Or.inl ⟨side_tri_vertices h _ _,right_half _ _⟩
  exhausted := by
    intro e link
    have root : (left (half (h 0) t.2)).val = Sum.inl t :=
      congrArg Sum.inl (triAt_sideAt t 0)
    have ht := (incident_at_tri root).mp link
    refine ⟨ccw e.val.1.2,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change e.val.1=sideAt t (ccw (ccw e.val.1.2))
      rw [ccw_inv,← ht,sideAt_triAt]
    · exact congrArg (fun t : Tri => t.2) ht
  midpoint_injective := by
    intro i j eq
    exact ccw_injective (congrArg Prod.snd (middleVertex_inj eq))

#print axioms point_injective
#print axioms midpoint_realized
#print axioms star

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
