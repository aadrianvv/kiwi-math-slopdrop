import KiwiLean.R404.BlockMesh
import KiwiLean.R404.ExteriorArms

/-! Localize the cost of a failed separation at the inner cut.
A pivotal change confined to a block implies a potential change on
the larger block. This last event is independent of every test at the
cut, which is essential when the ambient square is very large. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal RectPivotal ArmMenger
open scoped Classical Topology

theorem block_reads {W : Set Site} {A : Set Config} (rd : Pivotal.ReadsSites W A) (B : Set Site) :
    Pivotal.ReadsSites (W \ B) (blockPivot A B) := by
  have move (x y : Config) (h : ∀ i ∈ W \ B, x i = y i) :
      x ∈ blockPivot A B → y ∈ blockPivot A B := by
    rintro ⟨⟨a,ma,ea⟩,⟨b,mb,eb⟩⟩
    have eq (z : Config) (hz : EqOn x z Bᶜ) : z ∈ A ↔ Block.refill B y z ∈ A := by
      apply rd
      intro i hi
      by_cases yes : i ∈ B
      · simp [Block.refill,yes]
      exact (hz yes).symm.trans ((h i ⟨hi,yes⟩).trans (ite_eq_right yes).symm)
    exact ⟨⟨_,(eq _ ea).mp ma,fun _ hi => (ite_eq_right hi).symm⟩,
      ⟨_,mt (eq _ eb).mpr mb,fun _ hi => (ite_eq_right hi).symm⟩⟩
  exact fun x y h => ⟨move x y h,move y x (fun i hi => (h i hi).symm)⟩

theorem grid_near {k t : ℕ} (_kp : 1 ≤ k) {y : Site}
    (hy : y ∈ cutGrid (16*t) (t/(4*k)) k) : latticeDist 0 y ≤ 25*t := by
  let m := t/(4*k)
  have cap : 4*k*m ≤ t := Nat.mul_div_le t (4*k)
  have line {j : ℤ} (hj : j ∈ lines (16*t) m k) : j.natAbs ≤ 25*t := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have big := Nat.mul_le_mul_right m (Finset.mem_range.mp hi).le
    rw [mul_assoc] at big cap
    have reach : (i:ℤ)*m ≤ 41*(t:ℤ) := by
      exact_mod_cast (show i*m ≤ 41*t by omega)
    have nonneg : 0 ≤ (i:ℤ)*m := by positivity
    omega
  simp only [cutGrid, Finset.mem_union, Finset.mem_image] at hy
  rcases hy with ((⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩ <;>
    have h := line hj <;> simp [latticeDist,siteRadius] <;> omega

def cutSites (z : Site) (t k : ℕ) :=
  (cutGrid (16*t) (t/(4*k)) k).image (fun y => z+y)

theorem cut_bound {r t k : ℕ} {z : Site} (tp : 0 < t) (kp : 1 ≤ k)
    (deep : innerBlock (4*r) z (16*t+3*t))
    (away : ∀ q ∈ boxAround z (16*t+3*t), 0 < q.2 ∧ q.2 < ((4*r:ℕ):ℤ))
    (mp : 0 < t/(4*k)) (wide : 3*(t/(4*k))+1 ≤ t)
    (size : 2*(16*t) ≤ 160*k*(t/(4*k))) (p : Icc (0:ℝ) 1) :
    blockMass p r t z ≤ (siteLaw p).real (exterior (4*r) z (16*t) (t/(4*k))) +
      blockMass p r (26*t) z * ∑ y ∈ cutSites z t k, phaseCost p 2 y (3*(t/(4*k))+1) t := by
  let A := horizontalRect 0 0 (4*r) (4*r)
  let U := blockPivot A (boxAround z (26*t))
  let s := 3*(t/(4*k))+1
  let E := fun y => U ∩ phaseEvent 2 y s t
  have sub : blockPivot A (boxAround z t) ⊆ exterior (4*r) z (16*t) (t/(4*k)) ∪
      ⋃ y ∈ cutSites z t k, E y := by
    intro ω h
    by_cases q : ω ∈ ⋃ y ∈ cutGrid (16*t) (t/(4*k)) k, phaseEvent 2 (z+y) s t
    · obtain ⟨y,hy,hit⟩ := mem_iUnion₂.mp q
      have u : ω ∈ U := block_mono (fun _ hx =>
        (show latticeDist z _ ≤ t from hx).trans (by omega : t ≤ 26*t)) A h
      exact Or.inr (mem_iUnion₂.mpr ⟨z+y,Finset.mem_image_of_mem _ hy,u,hit⟩)
    exact Or.inl (exterior_separates tp (by omega) deep away mp kp wide size ⟨h,q⟩)
  apply (measureReal_mono sub (measure_ne_top (siteLaw p) _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le _ E).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  have dist : latticeDist z (z+u) ≤ 25*t := by
    simpa only [add_zero] using (latticeDist_add_left z 0 u).trans_le (grid_near kp hu)
  refine measureReal_inter_of_reads p ((axisRectangle_finite 0 0 _ _).subset sdiff_subset)
    ((finite_boxAround _ _).subset inter_subset_left) ?_ (block_reads (rect_reads (4*r) (4*r)) (boxAround z (26*t))) (shell_reads 2 (z+u) s t)
  apply Set.disjoint_left.mpr
  intro x hx hit
  apply hx.2
  exact (latticeDist_triangle z (z+u) x).trans (by have : latticeDist (z+u) x ≤ t := hit.1; omega)

#print axioms cut_bound
end KiwiLean.R404.Triangular.Nolin.Gates
