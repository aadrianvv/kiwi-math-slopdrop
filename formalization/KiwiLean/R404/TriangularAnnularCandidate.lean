import KiwiLean.R404.TriangularContourBoxes

/-! R404: all simple lattice circuits satisfying the prescribed box
and annular conditions form a finite type. Simplicity bounds the
number of vertices by the exact size of the box. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

def AnnularCandidate (center : Site) (t : ℕ) :=
  {C : LatticeCycle // C.Surrounds center ∧
    ∀ x ∈ C.vertices, t/2 ≤ latticeDist center x ∧ x ∈ boxAround center t}

namespace AnnularCandidate

variable {center : Site} {t : ℕ}

abbrev inside (C : AnnularCandidate center t) := C.val.inside center
abbrev boundary (C : AnnularCandidate center t) := C.val.vertices

theorem boundary_subset_box (C : AnnularCandidate center t) :
    C.boundary ⊆ boxAround center t := fun x hx => (C.property.2 x hx).2

theorem boundary_lower (C : AnnularCandidate center t) {x : Site} (hx : x ∈ C.boundary) :
    t/2 ≤ latticeDist center x := (C.property.2 x hx).1

theorem inside_subset_box (C : AnnularCandidate center t) :
    C.inside ⊆ boxAround center t := C.val.inside_subset_box_of_vertices C.property.1 C.boundary_subset_box

theorem inner_box_inside (C : AnnularCandidate center t) (ht : 20 ≤ t) :
    boxAround center (t/4) ⊆ C.inside :=
  C.val.box_subset_inside_of_vertices_outside (by
    apply Set.disjoint_left.mpr
    intro x hx hb
    have hu : latticeDist center x ≤ t/4 := hx
    have hl := C.boundary_lower hb
    omega)

theorem finite_inside (C : AnnularCandidate center t) : C.inside.Finite :=
  (finite_boxAround _ _).subset C.inside_subset_box

theorem order_lt_boxCard (C : AnnularCandidate center t) :
    C.val.order < (boxAround center t).ncard := by
  let _ : Fintype (boxAround center t) := (finite_boxAround center t).fintype
  let f (i : Fin (C.val.order+1)) : boxAround center t :=
    ⟨C.val.vertex i.castSucc,C.boundary_subset_box ⟨i.castSucc,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => C.val.simple (congrArg Subtype.val h)
  have he := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Set.fintypeCard_eq_ncard] at he
  omega

/-- An injective finite encoding of simple cycle witnesses. -/
def code (C : AnnularCandidate center t) :
    (n : Fin ((boxAround center t).ncard+1)) × (Fin (n.val+2) → boxAround center t) :=
  ⟨⟨C.val.order,(C.order_lt_boxCard).trans (Nat.lt_succ_self _)⟩,
    fun j => ⟨C.val.vertex j,C.boundary_subset_box ⟨j,rfl⟩⟩⟩

theorem code_injective : Function.Injective (code (center := center) (t := t)) := by
  intro C D h
  have hn := congrArg (fun z => z.1.val) h
  apply Subtype.ext
  obtain ⟨C,hC⟩ := C
  obtain ⟨D,hD⟩ := D
  obtain ⟨n,u,hu₁,hu₂,hu₃⟩ := C
  obtain ⟨m,v,hv₁,hv₂,hv₃⟩ := D
  change n = m at hn
  subst m
  have hv := (Sigma.ext_iff.mp h).2
  have hv' : (fun j : Fin (n+2) => (⟨u j, _⟩ : boxAround center t)) =
      (fun j : Fin (n+2) => (⟨v j, _⟩ : boxAround center t)) := eq_of_heq hv
  have he : u = v := funext fun j => congrArg Subtype.val (congrFun hv' j)
  subst v
  rfl

instance : Finite (AnnularCandidate center t) := by
  let _ : Finite (boxAround center t) := (finite_boxAround center t).to_subtype
  exact Finite.of_injective code code_injective

instance : Fintype (AnnularCandidate center t) := Fintype.ofFinite _

end AnnularCandidate

#print axioms AnnularCandidate.order_lt_boxCard
#print axioms AnnularCandidate.code_injective

end KiwiLean.R404.Triangular
