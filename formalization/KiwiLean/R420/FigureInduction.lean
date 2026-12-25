module

public import KiwiLean.R420.FigureSlice
public import KiwiLean.R420.Duality

/-! # Reduction to Hodge–Riemann on the vertex figures

Only the odd-dimensional input is required. Applied directly it gives
injectivity on the vertex images, and summing its positive local terms
gives hard Lefschetz on the entire polytope. -/
public section
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Origin
set_option autoImplicit false
universe u

@[expose] def HRIn (e : ℕ) :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (Λ : Complex W) (φ : Fin e → W → ℝ),
    Boundary Λ (Submodule.span ℝ (Set.range (prepend 1 φ))) → Centered φ →
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1 →
    HodgeRiemann Λ φ

variable {V : Type u} [DecidableEq V] [Fintype V] {d e : ℕ}
    {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ 1
include p z full

theorem hard_self (hr : HodgeRiemann Δ θ) : HardLefschetz Δ θ := by
  obtain ⟨tr,h⟩ := PositiveTrace.exists_trace p z full
  rintro i r size ⟨a,ha⟩ zero
  apply Subtype.ext
  change l^r * a = 0 at zero
  change a = 0
  by_contra nz
  have pos := hr tr h i r size a ha (by rw [pow_succ',mul_assoc,zero,mul_zero]) nz
  rw [zero,zero_mul,map_zero,mul_zero] at pos
  exact lt_irrefl _ pos

namespace Figure

theorem local_data (hd : 3 ≤ d) (dim : e+1 = d) (v : V)
    [Fintype (Δ.Neighbors v)] :
    ∃ (φ : Fin e → Δ.Neighbors v → ℝ)
      (f : Canonical.Ring Δ θ →ₐ[ℝ] Canonical.Ring (Δ.link v) φ),
      Boundary (Δ.link v) (Submodule.span ℝ (Set.range (prepend 1 φ))) ∧
      Centered φ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1 ∧
      Section.Slice U (linear (Δ.link v) φ) f (vertex Δ θ v) ∧
      f l = descend (Δ.link v) φ 1 := by
  obtain ⟨_,_,_,⟨w,hw⟩,eq⟩ := (p _).mp (Δ.vertex v)
  have ne : w ≠ v := fun h => hw.ne' ((eq _).mp (Finset.mem_singleton.mpr h))
  have g := p.graph (by omega) (Section.one_mem θ)
  obtain ⟨x,hx,pk⟩ := peak z g ⟨w,ne⟩
  obtain ⟨φ,m,b,c,r⟩ := frame pk g hx p z full dim
  exact ⟨φ,_,b,c,r,slice pk hx m z,support pk m⟩

theorem hard (hd : 3 ≤ d) (dim : e+1 = d) (hr : HRIn.{u} e) : HardLefschetz Δ θ := by
  classical
  apply hard_of_vertex_hr p z full
  intro tr ht v
  obtain ⟨φ,f,b,c,r,h,eq⟩ := local_data p z full hd dim v
  exact vertex_hr p z full ht dim b c r h eq (hr _ _ _ b c r)

theorem links {k : ℕ} (size : d = k+2+(k+2)) (dim : e+1 = d) (hr : HRIn.{u} e) :
    Natural.Links Δ θ k l := by
  classical
  intro v a ha zero
  obtain ⟨φ,f,b,c,r,h,eq⟩ := local_data p z full (by omega) dim v
  obtain ⟨tr,soc⟩ := polytope_socle p z full
  obtain ⟨τ,top⟩ := polytope_socle b c r
  have soc' := Eq.mp (congrArg (fun n => Socle U n tr) dim.symm) soc
  have q : f (l*a) = 0 := h.inj soc' top (i:=k+1+1) (by omega)
    (Natural.up (Section.form_linear _) ha) (by rw [mul_left_comm]; exact zero)
  rw [map_mul,eq] at q
  have reg := hard_self b c r (hr _ _ _ b c r) (k+1) 1 (by omega)
  rw [pow_one] at reg
  exact h.ker _ (congrArg Subtype.val (reg ⟨_,h.project ha⟩ q))

end Figure

omit p z full in
theorem injectivity_of_hr {k : ℕ} (size : d = k+2+(k+2))
    (hr : HRIn.{u} (d-1)) : InjectivityIn.{u} d k := by
  intro W _ _ D t b c r
  have dim : d-1+1 = d := by omega
  exact ⟨Figure.hard b c r (by omega) dim hr (k+1) 2 (by omega),
    Figure.links b c r size dim hr⟩

#print axioms Figure.hard
#print axioms injectivity_of_hr
end KiwiLean.R420
