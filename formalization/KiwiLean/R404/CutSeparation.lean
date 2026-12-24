import KiwiLean.R404.CutEvents

/-! Outside the bad event, all the stopped paths are separated in a
whole band, including points attained before their first rim contact. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set Pivotal Nolin.Gates
open scoped Classical

variable {inner : Bool} {R r m n : ℕ} {a b d e x y z : Site} {ω : Config}

private theorem grid_side (hz : z ∈ cutGrid R m n) :
    z.1 = R ∨ z.1 = -(R:ℤ) ∨ z.2 = R ∨ z.2 = -(R:ℤ) := by
  simp only [cutGrid, Finset.mem_union, Finset.mem_image] at hz
  rcases hz with ((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)|⟨j,_,rfl⟩ <;> simp

def layer (inner : Bool) (R : ℕ) (u : Site) :=
  if inner then latticeDist 0 u ≤ R else R ≤ latticeDist 0 u

private theorem straight (M : Mesh R m r n) (inner : Bool) (hz : z ∈ cutGrid R m n)
    (margin : min x.1.natAbs x.2.natAbs + 2*r < R) (near : latticeDist z x ≤ m) :
    ∃ s t : Bool, ∀ u, layer inner R u → u ∈ boxAround z r → above s t z u := by
  have bound := M.rr
  have small := M.mr
  rw [dist_formula] at near
  have avoid : min z.1.natAbs z.2.natAbs + r < R := by omega
  rcases grid_side hz with h|h|h|h
  · refine ⟨true,inner,?_⟩
    intro u hu hi
    change latticeDist z u ≤ r at hi
    rw [dist_formula] at hi
    cases inner <;> simp [layer,latticeDist,siteRadius,above,orientSite] at hu ⊢ <;> omega
  · refine ⟨true,!inner,?_⟩
    intro u hu hi
    change latticeDist z u ≤ r at hi
    rw [dist_formula] at hi
    cases inner <;> simp [layer,latticeDist,siteRadius,above,orientSite] at hu ⊢ <;> omega
  · refine ⟨false,inner,?_⟩
    intro u hu hi
    change latticeDist z u ≤ r at hi
    rw [dist_formula] at hi
    cases inner <;> simp [layer,latticeDist,siteRadius,above,orientSite] at hu ⊢ <;> omega
  refine ⟨false,!inner,?_⟩
  intro u hu hi
  change latticeDist z u ≤ r at hi
  rw [dist_formula] at hi
  cases inner <;> simp [layer,latticeDist,siteRadius,above,orientSite] at hu ⊢ <;> omega

namespace Slice
variable {U V : Set Site} (A : Slice inner R U a b)

theorem location : ∀ u ∈ A.region, layer inner R u := by
  cases inner
  · exact A.outside
  exact fun _ hu => A.inside hu

theorem separated {i j : Bool}
    (B : Slice inner R V d e) (off : Disjoint U V)
    (color : ∀ x ∈ U, ω x = i) (other : ∀ y ∈ V, ω y = j)
    (start : 2*latticeDist 0 a ≤ R ∨ 2*R ≤ latticeDist 0 a)
    (finish : 2*latticeDist 0 b ≤ R ∨ 2*R ≤ latticeDist 0 b)
    (base : 2*latticeDist 0 d ≤ R ∨ 2*R ≤ latticeDist 0 d)
    (M : Mesh R m r n) (safe : ω ∉ unsafeCut R m r n)
    (hx : x ∈ A.region) (low : R ≤ latticeDist 0 x + m) (high : latticeDist 0 x ≤ R+m)
    (hy : y ∈ B.region) : 2*m < latticeDist x y := by
  by_contra! h
  have mp := M.mp
  have rr := M.rr
  have mr := M.mr
  have margin := corner_margin M safe (fun i hi => color i (A.sub hi)) start (A.back hx) high
  obtain ⟨c,hc,small⟩ := cutGrid_cover M.grid M.mp M.np low high
  have lo := cutGrid_far hc
  have hi : latticeDist 0 c ≤ R+m := by
    have := latticeDist_triangle 0 x c
    rw [latticeDist_comm x c] at this
    rcases grid_side hc with eq|eq|eq|eq <;>
      simp only [latticeDist,siteRadius,sub_zero,Prod.fst_sub,Prod.snd_sub] at small margin high ⊢ <;>
      omega
  have far {u : Site} (fu : 2*latticeDist 0 u ≤ R ∨ 2*R ≤ latticeDist 0 u) :
      u ∉ boxAround c r := fun hit => far_from_band fu M lo hi
        ((show latticeDist c u ≤ r from hit).trans (by omega))
  obtain ⟨s,t,up⟩ := straight M inner hc margin small
  have close := latticeDist_triangle c x y
  apply safe
  refine Or.inr (mem_iUnion₂.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hi⟩,?_⟩)
  exact A.near_collision B off color other mr (far start) (far finish) (far base)
    (fun u hu => up u (A.location u hu)) (fun u hu => up u (B.location u hu))
    hx hy (by omega) (by omega)

end Slice
#print axioms Slice.separated
end KiwiLean.R404.Triangular.Shore
