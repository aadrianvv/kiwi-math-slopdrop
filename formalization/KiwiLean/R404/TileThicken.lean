import KiwiLean.R404.TileDouble

/-! Doubling respects both lattice walks and the complementary escape condition. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Double
variable {x y z p q : Site} {V : Set Site}

def cover (V : Set Site) : Set Site := {p | ∃ x ∈ V, Near (x+x) p}

theorem even : x+x ∈ cover V ↔ x ∈ V := by
  constructor
  · rintro ⟨z,hz,h⟩
    rwa [← nodes h]
  exact fun h => ⟨x,h,Or.inl rfl⟩

theorem finite (fin : V.Finite) : (cover V).Finite := by
  have one (x : Site) : {p | Near (x+x) p}.Finite := by
    refine ((finite_Icc (x.1+x.1-1) (x.1+x.1+1)).prod
      (finite_Icc (x.2+x.2-1) (x.2+x.2+1))).subset ?_
    intro p h
    simp only [mem_ofPred_eq,near_iff,abs_le,Prod.fst_add,Prod.snd_add] at h
    simp only [mem_prod,mem_Icc]
    omega
  exact (fin.biUnion fun x _ => one x).subset
    (by rintro p ⟨x,hx,a⟩; exact mem_biUnion hx a)

theorem lift {U W : Set Site}
    (mid : ∀ a ∈ U, ∀ b ∈ U, Near a b → a+b ∈ W) (w : Walk U x y) :
    Walk W (x+x) (y+y) := by
  obtain ⟨s,w⟩ := w
  induction w with
  | refl => exact .refl (mid _ s _ s (Or.inl rfl))
  | @tail a b prev edge ih =>
    have t := (show Walk U x a from ⟨s,prev⟩).target_mem
    have e : Near a b := Or.inr edge.1
    have m := mid a t b edge.2 e
    have back := (half e.symm).symm
    rw [add_comm b a] at back
    exact (ih.trans ((half e).walk ih.target_mem m)).trans
      (back.walk m (mid _ edge.2 _ edge.2 (Or.inl rfl)))

theorem domain (dom : Domain V) : Domain (cover V) := by
  have zero := even.mpr dom.2.1
  rw [zero_add] at zero
  refine ⟨finite dom.1,zero,?_,?_⟩
  · rintro p hp
    obtain ⟨x,hx,e⟩ := hp
    have a : Walk (cover V) (0+0) (x+x) :=
      lift (fun a h _ _ e => ⟨a,h,half e⟩) (dom.2.2.1 x hx)
    rw [zero_add] at a
    exact a.trans (e.walk (even.mpr hx) ⟨x,hx,e⟩)
  intro p out R
  obtain ⟨x,e⟩ := net p
  have miss : x ∉ V := fun hx => out ⟨x,hx,e⟩
  obtain ⟨y,h,far⟩ := dom.2.2.2 x miss R
  refine ⟨y+y,(e.symm.walk (U := (cover V)ᶜ) out (fun m => miss (even.mp m))).trans
    (lift ?_ h),?_⟩
  · rintro a ha b hb ab ⟨z,hz,c⟩
    rcases midpoint ab c with rfl|rfl
    · exact ha hz
    exact hb hz
  rw [euclideanRadius,equilateral_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold euclideanRadius at far
  linarith [norm_nonneg (equilateral y)]

#print axioms domain
end Double

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
