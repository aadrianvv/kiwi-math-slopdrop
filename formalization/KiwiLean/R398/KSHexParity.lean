import KiwiLean.R398.KSHexLattice
import KiwiLean.R398.KSFacePrimitive

/-! # Exact incidence sums and the even honeycomb edge form
At a midpoint the two halves agree if there is no disorder.
At elementary triangles the sum of the three side bits then vanishes.
This is the cellular cocycle, for the literal subdivided honeycomb. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

def fullBits {V : Set Site} (σ : Edge V → ZMod 2) (e : RawEdge) : ZMod 2 :=
  if h : Active V e.1 then σ ⟨e,h⟩ else 0

theorem fullBits_active {V : Set Site} (σ : Edge V → ZMod 2) {e : RawEdge}
    (h : Active V e.1) : fullBits σ e=σ ⟨e,h⟩ := by
  simp [fullBits,h]

theorem fullBits_inactive {V : Set Site} (σ : Edge V → ZMod 2) {e : RawEdge}
    (h : ¬ Active V e.1) : fullBits σ e=0 := by
  simp [fullBits,h]

theorem tri_boundary {V : Set Site} [Finite V] {t : Tri} {x : Vertex V}
    (hx : x.val=Sum.inl t) (σ : Edge V → ZMod 2) :
    (graph V).boundary σ x=∑ i : Fin 3, fullBits σ (sideAt t i,t.2) := by
  simp only [HalfGraph.boundary,incident_at_tri hx,← Finset.sum_filter]
  let L : Finset (Edge V) := Finset.univ.filter fun e => triAt e.val=t
  let R : Finset (Fin 3) := Finset.univ.filter fun i => Active V (sideAt t i)
  have lm (e : Edge V) : e∈L ↔ triAt e.val=t := by simp [L]
  have rm (i : Fin 3) : i∈R ↔ Active V (sideAt t i) := by simp [R]
  have eq (e : Edge V) (atT : triAt e.val=t) : (sideAt t e.val.1.2,t.2)=e.val := by
    refine Prod.ext ?_ ?_
    · rw [← atT,sideAt_triAt]
    · exact congrArg (fun q : Tri => q.2) atT.symm
  have H : (∑ e ∈ L, σ e) = ∑ i ∈ R, fullBits σ (sideAt t i,t.2) := by
    apply Finset.sum_nbij (fun e : Edge V => e.val.1.2)
    · intro e he
      apply (rm _).mpr
      exact congrArg Prod.fst (eq e ((lm e).mp he)) ▸ e.property
    · intro a ha b hb k
      exact Subtype.ext (inj_tri_dir (((lm a).mp ha).trans ((lm b).mp hb).symm) k)
    · intro i hi
      let e : Edge V := half ((rm i).mp hi) t.2
      exact ⟨e,(lm _).mpr (triAt_sideAt t i),rfl⟩
    · intro e he
      rw [eq e ((lm e).mp he),fullBits_active σ e.property]
  change (∑ e ∈ L, σ e) = _
  rw [H]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ off
  exact fullBits_inactive σ (fun h => off ((rm i).mpr h))

theorem even_tri_sum {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) (t : Tri) :
    (∑ i : Fin 3, fullBits ξ.val (sideAt t i,t.2))=0 := by
  by_cases h : Sum.inl t ∈ vertexSet V
  · rw [← tri_boundary (x := ⟨_,h⟩) rfl,ξ.property]
    rfl
  · apply Finset.sum_eq_zero
    intro i _
    apply fullBits_inactive
    intro active
    apply h
    exact Or.inl ⟨half active t.2,congrArg Sum.inl (triAt_sideAt t i)⟩

theorem even_two_halves {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0)
    (m : Mid) : fullBits ξ.val (m,false)=fullBits ξ.val (m,true) := by
  by_cases h : Active V m
  · rw [fullBits_active _ h,fullBits_active _ h]
    have eq := mid_boundary h ξ.val
    rw [ξ.property,Pi.zero_apply] at eq
    have self := ZModModule.add_self (ξ.val (half h false))
    exact add_left_cancel (self.trans eq)
  · rw [fullBits_inactive _ h,fullBits_inactive _ h]

def evenSide {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) (m : Mid) : ZMod 2 :=
  fullBits ξ.val (m,false)

theorem fullBits_even {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) (m : Mid) (b : Bool) :
    fullBits ξ.val (m,b)=evenSide ξ m := by
  cases b
  · rfl
  · exact (even_two_halves ξ m).symm

theorem even_closedTriangles {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) :
    closedTriangles (fun i j => evenSide ξ ((i,j),0))
      (fun i j => evenSide ξ ((i,j),1)) (fun i j => evenSide ξ ((i,j),2)) := by
  intro i j
  have lower := even_tri_sum ξ ((i,j),false)
  have upper := even_tri_sum ξ ((i,j),true)
  rw [Fin.sum_univ_three] at lower upper
  simp only [fullBits_even] at lower upper
  have l : evenSide ξ ((i,j),0)+evenSide ξ ((i,j),1)+evenSide ξ ((i,j),2)=0 := by
    simpa [sideAt] using lower
  have u : evenSide ξ ((i,j+1),0)+evenSide ξ ((i+1,j),1)+evenSide ξ ((i,j),2)=0 := by
    simpa [sideAt,sideShift,east,north] using upper
  constructor
  · have eq : evenSide ξ ((i,j),0)+evenSide ξ ((i,j),2)+evenSide ξ ((i,j),1)=0 := by
      rwa [add_right_comm]
    exact add_right_cancel (eq.trans (ZModModule.add_self (evenSide ξ ((i,j),1))).symm)
  · have eq : evenSide ξ ((i,j),2)+evenSide ξ ((i,j+1),0)+evenSide ξ ((i+1,j),1)=0 := by
      rw [add_comm (evenSide ξ ((i,j),2)),add_right_comm]
      exact u
    exact add_right_cancel (eq.trans (ZModModule.add_self (evenSide ξ ((i+1,j),1))).symm)

def evenPotential {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) (x : Site) : ZMod 2 :=
  gridPotential (fun i j => evenSide ξ ((i,j),0)) (fun i j => evenSide ξ ((i,j),1)) x.1 x.2

theorem evenPotential_side {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0) (m : Mid) :
    evenPotential ξ (face₁ m)-evenPotential ξ (face₀ m)=evenSide ξ m := by
  obtain ⟨⟨i,j⟩,k⟩ := m
  have h := even_closedTriangles ξ
  fin_cases k
  · simpa [evenPotential,face₀,face₁,east] using gridPotential_horizontal h i j
  · simpa [evenPotential,face₀,face₁,north] using
      gridPotential_vertical (fun i j => evenSide ξ ((i,j),0))
        (fun i j => evenSide ξ ((i,j),1)) i j
  · simpa [evenPotential,face₀,face₁,east,north] using gridPotential_diagonal h i j

theorem adjacent_faces {x y : Site} (h : adjacent x y) :
    ∃ m : Mid, (face₀ m=x ∧ face₁ m=y) ∨ (face₀ m=y ∧ face₁ m=x) := by
  rcases adjacent_coordinate_cases h with rfl|rfl|rfl|rfl|⟨i,j,p|p⟩
  · exact ⟨(x,0),Or.inl ⟨by simp [face₀],by cases x; simp [face₁,east]⟩⟩
  · exact ⟨(y,0),Or.inr ⟨by simp [face₀],by cases y; simp [face₁,east]⟩⟩
  · exact ⟨(x,1),Or.inl ⟨by simp [face₀],by cases x; simp [face₁,north]⟩⟩
  · exact ⟨(y,1),Or.inr ⟨by simp [face₀],by cases y; simp [face₁,north]⟩⟩
  · refine ⟨((i,j),2),Or.inl ⟨?_,?_⟩⟩ <;> simp [p.1,p.2,face₀,face₁,east,north]
  · refine ⟨((i,j),2),Or.inr ⟨?_,?_⟩⟩ <;> simp [p.1,p.2,face₀,face₁,east,north]

theorem evenPotential_outside_step {V : Set Site} [Finite V] (ξ : LoopFibre (graph V) 0)
    {x y : Site} (hx : x∉V) (hy : y∉V) (edge : adjacent x y) :
    evenPotential ξ y-evenPotential ξ x=0 := by
  obtain ⟨m,h|h⟩ := adjacent_faces edge
  · have inactive : ¬ Active V m := by simp [Active,h.1,h.2,hx,hy]
    have eq := evenPotential_side ξ m
    rwa [h.1,h.2,evenSide,fullBits_inactive _ inactive] at eq
  · have inactive : ¬ Active V m := by simp [Active,h.1,h.2,hx,hy]
    have eq := evenPotential_side ξ m
    rw [h.1,h.2,evenSide,fullBits_inactive _ inactive] at eq
    exact sub_eq_zero.mpr (sub_eq_zero.mp eq).symm

#print axioms tri_boundary
#print axioms even_closedTriangles
#print axioms evenPotential_outside_step

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
