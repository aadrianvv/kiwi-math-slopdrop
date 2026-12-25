import KiwiLean.R420.WallHVector
import KiwiLean.R420.BaseSimplexHR

/-! Initial chamber HR: a centered full-dimensional simplex has exactly
one graded generator in each degree. Actual face-ring dimensions follow
from the shell/face polynomial, and the primitive sign is then immediate. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.Koszul P26a.FaceRing P26a.FaceRing.Canonical Origin
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
    (card : Fintype.card V=d+1)

include p full card in
theorem simplex_faces : faces Δ = Finset.univ.powerset.erase Finset.univ := by
  classical
  have eq : Submodule.span ℝ (Set.range (prepend 1 θ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [full,finrank_pi,card]
  ext s
  rw [mem_faces,Finset.mem_erase,Finset.mem_powerset]
  constructor
  · intro hs
    obtain ⟨b,_,_,⟨j,jp⟩,zero⟩ := (p _).mp hs
    refine ⟨?_,Finset.subset_univ _⟩
    intro e
    have zj := (zero j).mp (e.symm ▸ Finset.mem_univ _)
    exact jp.ne' zj
  · rintro ⟨ne,_⟩
    let b (i : V) : ℝ := if i∈s then 0 else 1
    have ex : ∃ i, i∉s := by
      by_contra! h
      exact ne (Finset.eq_univ_of_forall h)
    obtain ⟨j,jm⟩ := ex
    apply (p _).mpr
    refine ⟨b,by rw [eq]; exact Submodule.mem_top,?_,⟨j,?_⟩,?_⟩
    · intro i
      unfold b
      split <;> simp
    · simp [b,jm]
    · intro i
      by_cases h : i∈s <;> simp [b,h]

include p z full card in
theorem simplex_HR : HodgeRiemann Δ θ := by
  classical
  let _ := Canonical.finite (Section.interpolate p z)
  intro tr t i r size a ha prim nz
  have ip := Section.interpolate p z
  have rank := Section.dim full
  obtain ⟨P⟩ := Facet.samples ip rank
  have back (s) (face : Δ.face s) : ∃ t : Facet Δ d, t.val \ P.negative t ⊆ s ∧ s⊆t.val := by
    obtain ⟨v,hv,sub⟩ := P.opposite.cover p z rank face
    rw [P.flip] at hv
    exact ⟨v,hv,sub⟩
  let S : Shell Δ d := ⟨P.height,P.negative,P.sub,fun _ => P.cover p z rank,back,P.high p z,P.low p z⟩
  have dims (j : ℕ) (hj : j≤d) : finrank ℝ (linear Δ θ ^ j : Submodule ℝ _)=1 := by
    have h := face_ring_coefficient S ip t j
    rw [simplex_faces p full card, simplex_face_coefficient _ (by simpa using card),ite_eq_left hj] at h
    omega
  exact rank_one_primitive (Section.form_linear _) (PositiveTrace.volume p z full t)
    (fun j hj => (dims j hj).le) size ha prim nz

#print axioms simplex_HR
end KiwiLean.R420.Wall
