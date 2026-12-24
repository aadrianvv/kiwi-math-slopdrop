import KiwiLean.R404.CutCollision

/-! Stop a simple walk at its first encounter with the square cut.
A close pair anywhere along the two stopped walks gives a collision
if their local portions lie on the same side of a line. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set Pivotal
open scoped Classical

def firstSide (inner : Bool) (R : ℕ) (z : Site) : Prop :=
  if inner then latticeDist 0 z < R else R < latticeDist 0 z

structure Slice (inner : Bool) (R : ℕ) (U : Set Site) (a b : Site) where
  p : latticeWalkGraph.Walk a b
  simple : p.IsPath
  inU : ∀ z ∈ p.support, z ∈ U
  k : ℕ
  bound : k ≤ p.length
  edge : latticeDist 0 (p.getVert k) = R
  strict : ∀ i < k, firstSide inner R (p.getVert i)

variable {inner : Bool} {R h r : ℕ} {a b d e c : Site} {U V : Set Site}

theorem sliced (w : Walk U a b) (near : firstSide inner R a)
    (far : firstSide (!inner) R b) : Nonempty (Slice inner R U a b) := by
  obtain ⟨p,sp,cover⟩ := exists_simple_walk w
  have found : ∃ k : ℕ, ¬firstSide inner R (p.getVert k) := by
    refine ⟨p.length,?_⟩
    rw [p.getVert_length]
    cases inner <;> simp [firstSide] at far ⊢ <;> omega
  let k := Nat.find found
  have strict (i : ℕ) (hi : i < k) : firstSide inner R (p.getVert i) :=
    not_not.mp (Nat.find_min found hi)
  have miss : ¬firstSide inner R (p.getVert k) := Nat.find_spec found
  have bound : k ≤ p.length := by
    by_contra! h
    have := strict p.length h
    rw [p.getVert_length] at this
    cases inner <;> simp [firstSide] at far this <;> omega
  have pos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,p.getVert_zero] at miss
    contradiction
  have previous := strict (k-1) (by omega)
  have step : adjacent (p.getVert (k-1)) (p.getVert k) := by
    simpa only [Nat.sub_add_cancel pos] using p.adj_getVert_succ (by omega : k-1 < p.length)
  have hi := (latticeDist_triangle 0 (p.getVert (k-1)) (p.getVert k)).trans
    (Nat.add_le_add le_rfl (adjacent_latticeDist_le_one step))
  have lo := (latticeDist_triangle 0 (p.getVert k) (p.getVert (k-1))).trans
    (Nat.add_le_add le_rfl (adjacent_latticeDist_le_one (adjacent_symm step)))
  refine ⟨p,sp,cover,k,bound,?_,strict⟩
  cases inner <;> simp [firstSide] at previous miss <;> omega

namespace Slice
variable (A : Slice inner R U a b)

def hit := A.p.getVert A.k
def region := A.p.getVert '' Icc 0 A.k

theorem on_edge : latticeDist 0 A.hit = R := A.edge

theorem sub : A.region ⊆ U := by
  rintro _ ⟨i,_,rfl⟩
  exact A.inU _ (A.p.getVert_mem_support i)

theorem stopped : A.region ⊆ insert A.hit {z | firstSide inner R z} := by
  rintro _ ⟨i,hi,rfl⟩
  rcases hi.2.eq_or_lt with rfl | lt
  · exact .inl rfl
  exact .inr (A.strict i lt)

theorem walk : Walk A.region a A.hit := by
  have path := walk_interval A.p (Nat.zero_le A.k) A.bound
  rwa [A.p.getVert_zero] at path

theorem back {x : Site} (hx : x ∈ A.region) : Walk A.region x a := by
  obtain ⟨i,hi,rfl⟩ := hx
  have path := (walk_interval A.p (Nat.zero_le i) (hi.2.trans A.bound)).symm
  rw [A.p.getVert_zero] at path
  exact path.mono (image_mono (Icc_subset_Icc le_rfl hi.2))

theorem inside (P : Slice true R U a b) : P.region ⊆ boxAround 0 R := by
  intro z hz
  rcases P.stopped hz with eq | small
  · exact (eq.symm ▸ P.on_edge.le : latticeDist 0 z ≤ R)
  exact (show latticeDist 0 z < R from small).le

theorem outside (P : Slice false R U a b) : ∀ z ∈ P.region, R ≤ latticeDist 0 z := by
  intro z hz
  rcases P.stopped hz with eq | large
  · exact eq.symm ▸ P.on_edge.ge
  exact (show R < latticeDist 0 z from large).le

theorem near_collision {s t : Bool} {ω : Config} {i j : Bool}
    (B : Slice inner R V d e) (off : Disjoint U V)
    (color : ∀ x ∈ U, ω x = i) (other : ∀ y ∈ V, ω y = j)
    (size : h ≤ r) (start : a ∉ boxAround c r) (finish : b ∉ boxAround c r)
    (base : d ∉ boxAround c r)
    (up : ∀ u ∈ A.region, u ∈ boxAround c r → above s t c u)
    (high : ∀ u ∈ B.region, u ∈ boxAround c r → above s t c u)
    {x y : Site} (hx : x ∈ A.region) (hy : y ∈ B.region)
    (near : latticeDist c x < h) (close : latticeDist c y ≤ h) :
    ω ∈ collision c h r := by
  obtain ⟨k,hk,rfl⟩ := hx
  have small : k < A.p.length := by
    refine lt_of_le_of_ne (hk.2.trans A.bound) ?_
    intro eq
    rw [eq,A.p.getVert_length] at near
    exact finish (near.le.trans size)
  let W := A.p.getVert '' Icc 0 k
  let X := A.p.getVert '' Icc (k+1) A.p.length
  have subW : W ⊆ A.region := image_mono (Icc_subset_Icc le_rfl hk.2)
  have subX : X ⊆ U := by
    rintro _ ⟨l,_,rfl⟩; exact A.inU _ (A.p.getVert_mem_support l)
  have diff : Disjoint W X := by
    apply disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have ij := A.simple.getVert_injOn hj.2 (hi.2.trans small.le) e
    have lo := hj.1
    have hi' := hi.2
    omega
  have p := (walk_interval A.p (Nat.zero_le k) small.le).symm
  have q := walk_interval A.p small le_rfl
  rw [A.p.getVert_zero] at p
  rw [A.p.getVert_length] at q
  have more := (latticeDist_triangle c (A.p.getVert k) (A.p.getVert (k+1))).trans
    (Nat.add_le_add le_rfl (adjacent_latticeDist_le_one (A.p.adj_getVert_succ small)))
  exact collide size near.le close (show latticeDist c (A.p.getVert (k+1)) ≤ h by omega)
    start base finish p (B.back hy) q (off.mono (subW.trans A.sub) B.sub) diff
    (off.symm.mono B.sub subX) (fun u hu => up u (subW hu)) high
    (fun u hu => color u (A.sub (subW hu))) (fun u hu => other u (B.sub hu)) (fun u hu => color u (subX hu))

end Slice
#print axioms Slice.near_collision
end KiwiLean.R404.Triangular.Shore
