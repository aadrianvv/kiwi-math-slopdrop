import KiwiLean.R404.HalfAnchor
import KiwiLean.R404.LargeWalkBarrier

/-! Count well-spaced mixed boundary contacts by extracting a family
of disjoint open walks. Every other successful interval contributes
one walk, because between any two selected intervals there is a
closed arm starting on the boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors)
open OrdinaryArms OrdinaryArms.RectangleBlock.Projection
open scoped Classical

variable {M h r : ℕ} {ω : Config}

def point (h : ℕ) (i : Fin M) : Site := (↑(4*(M*h) + 3*(i.val*h)),1)
def room (n : ℕ) := strictBox 0 0 (12*n) (20*(12*n))

private theorem horizontal (h : ℕ) (i : Fin M) :
    4*((M*h:ℕ):ℤ) ≤ (point h i).1 ∧ (point h i).1 ≤ 7*((M*h:ℕ):ℤ) := by
  have := Nat.mul_le_mul_right h i.isLt.le
  simp only [point]
  omega

private theorem ordered {a b : Site} (hp : 0 < h) {i j : Fin M} (lt : i < j)
    (left : a ∈ boxAround (point h i) h) (right : b ∈ boxAround (point h j) h) :
    a.1 < b.1 := by
  have step := Nat.mul_le_mul_right h (show i.val+1 ≤ j.val from lt)
  rw [add_mul,one_mul] at step
  change latticeDist _ a ≤ h at left
  change latticeDist _ b ≤ h at right
  simp only [dist_formula,point] at left right
  omega

private theorem room_inside (i : Fin M) (hp : 0 < h) :
    area (point h i) (2*(M*h)) ⊆ room (M*h) := by
  intro z hz
  have pos : 0 < M*h := Nat.mul_pos (by have := i.isLt; omega) hp
  have low : (1:ℤ) ≤ z.2 := hz.1
  have d : latticeDist (point h i) z ≤ 2*(M*h) := hz.2
  rw [dist_formula,show (point h i).2 = 1 from rfl] at d
  have := horizontal h i
  change 0 < z.1 ∧ z.1 < 0 + ((12*(M*h):ℕ):ℤ) ∧ 0 < z.2 ∧ z.2 < 0 + ((20*(12*(M*h)):ℕ):ℤ)
  omega

private theorem crop (i j : Fin M) (size : 12*(M*h) < r) :
    area (point h i) (2*(M*h)) ⊆ area (point h j) (r-1) := by
  intro z hz
  have d : latticeDist (point h i) z ≤ 2*(M*h) := hz.2
  have := horizontal h i
  have := horizontal h j
  refine ⟨hz.1,?_⟩
  change latticeDist _ z ≤ r-1
  rw [dist_formula,show (point h i).2 = 1 from rfl] at d
  rw [dist_formula,show (point h j).2 = 1 from rfl]
  omega

private def patch (ω : Config) (h : ℕ) (i : Fin M) (a : Site) :=
  {z | Walk (openSites ω ∩ area (point h i) (2*(M*h))) a z}

private theorem patch_forces (i : Fin M) (hp : 0 < h) (size : 12*(M*h) < r)
    {a b : Site} (start : a ∈ boxAround (point h i) h)
    (stop : latticeDist (point h i) b = r)
    (w : Walk (openSites ω ∩ area (point h i) r) a b) :
    ColorForces (patch ω h i a) ω (largeWalk (room (M*h)) (M*h)) := by
  have big := Nat.le_mul_of_pos_left h (show 0 < M by have := i.isLt; omega)
  have short : latticeDist (point h i) a ≤ h := start
  obtain ⟨u,hu,walk⟩ := walk_first_hit_radius_prefix w
    (show a ∈ boxAround (point h i) (2*(M*h)) from short.trans (by omega))
    (show b ∉ boxAround (point h i) (2*(M*h)) from not_le.mpr (show 2*(M*h) < latticeDist (point h i) b by omega))
  have prefixW : Walk (openSites ω ∩ area (point h i) (2*(M*h))) a u :=
    walk.mono (by rintro _ ⟨⟨op,low,_⟩,sm⟩; exact ⟨op,low,sm⟩)
  have span := latticeDist_triangle (point h i) a u
  rw [dist_formula a u] at span
  intro ν he
  refine ⟨a,u,?_,?_⟩
  · have track := prefixW.restrict_of_component (V:=patch ω h i a) (fun _ hx => hx)
    apply track.mono
    intro z hz
    exact ⟨(he hz.2).trans hz.1.1,room_inside i hp hz.1.2⟩
  simp only [← Int.natCast_natAbs]
  omega

theorem repeated_of_hits {k : ℕ} (hp : 0 < h) (size : 12*(M*h) < r)
    (hits : 2*k ≤ (Finset.univ.filter (fun i : Fin M => ω ∈ both (point h i) h r true)).card) :
    ω ∈ repeatedColorOccurrence (largeWalk (room (M*h)) (M*h)) k := by
  let S := Finset.univ.filter (fun i : Fin M => ω ∈ both (point h i) h r true)
  let f : Fin (2*k) ↪o Fin M := S.orderEmbOfCardLe hits
  have good (j : Fin (2*k)) : ω ∈ both (point h (f j)) h r true :=
    (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hits j)).2
  let e (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
  let m (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
  let index i := f (e i)
  choose a start on b stop walk using fun i : Fin k => (good (e i)).1
  let W i := patch ω h (index i) (a i)
  have no_link (i j : Fin k) (lt : i < j) : Disjoint (W i) (W j) := by
    obtain ⟨v,hv,lo,u,hu,dark⟩ := (good (m i)).2
    have le : f (e i) < f (m i) := f.strictMono (show (e i).val < (m i).val by dsimp [e,m]; omega)
    have ge : f (m i) < f (e j) := f.strictMono (show (m i).val < (e j).val by dsimp [e,m]; omega)
    apply disjoint_left.mpr
    intro z x y
    have line (t : Fin k) (hit : z ∈ W t) :
        Walk (openSites ω ∩ area (point h (f (m i))) (r-1)) (a t) z :=
      Walk.mono (inter_subset_inter Subset.rfl (crop (index t) (f (m i)) size)) hit
    exact intervening (ω:=ω) (c:=point h (f (m i))) (r:=r) (by omega) (on i rfl) (on j rfl) (lo rfl)
      (ordered hp le (start i) hv) (ordered hp ge hv (start j)) hu dark
      ((line i x).trans (line j y).symm)
  exact ⟨W,fun {i j} ne => (lt_or_gt_of_ne ne).elim (no_link i j)
    (fun h => (no_link j i h).symm),fun i => patch_forces _ hp size (start i) (stop i) (walk i)⟩

#print axioms repeated_of_hits
end KiwiLean.R404.Triangular.Shore
