import KiwiLean.R398.KSHexLattice
import KiwiLean.R398.KSFirstHit

/-! # Exact plane-lattice embedding of honeycomb half-edges
In triangular integer coordinates the doubled centers of elementary
triangles and their sides embed into a rotated, rescaled triangular
lattice. Edges become unit lattice edges, so the existing planar-edge,
winding and crosscut results apply without any rounding. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def plot (u : RawVertex) : Site :=
  match u with
  | Sum.inl (⟨⟨i,j⟩,up⟩) => (4*i+2*j+(if up then 4 else 2),-2*i+2*j)
  | Sum.inr (⟨⟨i,j⟩,k⟩) => (4*i+2*j+(![2,1,3] : Fin 3 → ℤ) k,
      -2*i+2*j+(![-1,1,0] : Fin 3 → ℤ) k)

theorem plot_injective : Function.Injective plot := by
  intro u v eq
  rcases u with ⟨⟨i,j⟩,a⟩|⟨⟨i,j⟩,a⟩ <;>
    rcases v with ⟨⟨k,l⟩,b⟩|⟨⟨k,l⟩,b⟩
  · cases a <;> cases b <;> simp [plot] at eq ⊢ <;> omega
  · cases a <;> fin_cases b <;> simp [plot] at eq ⊢ <;> omega
  · fin_cases a <;> cases b <;> simp [plot] at eq ⊢ <;> omega
  · fin_cases a <;> fin_cases b <;> simp [plot] at eq ⊢ <;> omega

theorem plot_edge (e : RawEdge) : adjacent (plot (Sum.inl (triAt e))) (plot (Sum.inr e.1)) := by
  obtain ⟨⟨⟨i,j⟩,k⟩,b⟩ := e
  cases b <;> fin_cases k <;>
    norm_num [plot,triAt,sideShift,east,north,adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] <;> omega

def embed {V : Set Site} : Vertex V ↪ Site where
  toFun x := plot x.val
  inj' := fun _ _ h => Subtype.ext (plot_injective h)

theorem joins_embed {V : Set Site} {e : Edge V} {x y : Vertex V}
    (j : (graph V).Joins e x y) : adjacent (embed x) (embed y) := by
  rcases j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₁,← h₂]
    exact plot_edge e.val
  · rw [← h₁,← h₂]
    exact adjacent_symm (plot_edge e.val)

theorem selected_walk_embed {V : Set Site} {σ : Edge V → ZMod 2} {x y : Vertex V} (S : Set (Vertex V))
    (p : ((graph V).selected σ).Walk x y) (hs : ∀ a ∈ p.support, a∈S) :
    Walk (embed '' S) (embed x) (embed y) := by
  induction p with
  | nil => exact Walk.refl ⟨_,hs _ (by simp),rfl⟩
  | @cons a v b ad p ih =>
    obtain ⟨e,j,_⟩ := ad
    have ax : embed a∈embed '' S := ⟨_,hs _ (by simp),rfl⟩
    have vx : embed v∈embed '' S := ⟨_,hs v (List.mem_cons_of_mem _ p.start_mem_support),rfl⟩
    have first := (Walk.refl ax).tail (joins_embed j) vx
    exact first.trans (ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)))

/-- Physical lattice coordinates before the equilateral embedding:
undo the integer rotation/change of scale with this explicit linear map. -/
def physicalCoords (x : Site) : ℝ × ℝ :=
  (((x.1:ℝ)-(x.2:ℝ))/6, ((x.1:ℝ)+2*(x.2:ℝ))/6)

theorem coords_triangle (t : Tri) : physicalCoords (plot (Sum.inl t)) =
    if t.2 then ((t.1.1:ℝ)+2/3,(t.1.2:ℝ)+2/3) else ((t.1.1:ℝ)+1/3,(t.1.2:ℝ)+1/3) := by
  obtain ⟨⟨i,j⟩,b⟩ := t
  cases b <;> norm_num [physicalCoords,plot] <;> constructor <;> ring

theorem coords_mid (m : Mid) : physicalCoords (plot (Sum.inr m)) =
    ((((face₀ m).1 : ℝ)+(face₁ m).1)/2,
      (((face₀ m).2 : ℝ)+(face₁ m).2)/2) := by
  obtain ⟨⟨i,j⟩,k⟩ := m
  fin_cases k <;> norm_num [physicalCoords,plot,face₀,face₁,east,north] <;> constructor <;> ring

#print axioms plot_injective
#print axioms plot_edge
#print axioms selected_walk_embed
#print axioms coords_mid

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
