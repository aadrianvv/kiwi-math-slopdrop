import KiwiLean.R404.FiniteOSSS
import KiwiLean.R404.TriangularRectRusso
import KiwiLean.R404.TriangularSiteLawMonotone
import KiwiLean.R404.TriangularReservoirScale

/-! Explore all open clusters meeting a chosen column. A site queried
far from that column has a neighbour with an open arm. Averaging over
well-separated columns makes all query probabilities small at once. -/

noncomputable section
namespace KiwiLean.R404.Triangular.RectPivotal
open Set MeasureTheory KiwiLean.R398.Arm Pivotal OSSS
open scoped ENNReal Classical

private theorem walk_meets_column {a b : Site} {V : Set Site} {k : ℤ}
    (walk : Walk V a b) (lo : a.1 ≤ k) (hi : k ≤ b.1) :
    ∃ c : Site, c.1 = k ∧ Walk V a c := by
  obtain ⟨av,steps⟩ := walk
  induction steps with
  | refl => exact ⟨a,le_antisymm lo hi,.refl av⟩
  | @tail x y old e ih =>
    by_cases h : k ≤ x.1
    · exact ih h
    · have near : (y.1 - x.1).natAbs ≤ 1 :=
        (le_max_left _ _).trans (adjacent_latticeDist_le_one e.1)
      exact ⟨y,by omega, av,old.tail e⟩

/-- All potential queries when exploring the open clusters of column k.
We overestimate the query set in the r-neighbourhood of the column. -/
def columnQueries (U : Set Site) (r : ℕ) (k : ℤ) (i : U) : Set (U → Bool) :=
  {z | (i.val.1-k).natAbs ≤ r ∨
    ∃ v ∈ boxAround i.val 1, fillBits U z ∈ fullPlaneArm v r}

/-- As long as no further query is possible, each open route from the
chosen column persists in every completion of the partial reading. -/
private theorem known_component {U : Set Site} {r : ℕ} {k : ℤ} {R : Finset U} {x : U → Bool}
    (done : ¬ ∃ i ∈ R, ∀ z, Agree R x z → z ∈ columnQueries U r k i)
    {c t : Site} (col : c.1 = k) (walk : Walk (openSites (fillBits U x) ∩ U) c t) :
    ∀ z, Agree R x z → Walk (openSites (fillBits U z) ∩ U) c t := by
  have known {a : Site} (h : a ∈ openSites (fillBits U x) ∩ U)
      (can : ∀ z, Agree R x z → z ∈ columnQueries U r k ⟨a,h.2⟩) :
      ∀ z, Agree R x z → a ∈ openSites (fillBits U z) ∩ U := by
    intro z hz
    have read : (⟨a,h.2⟩ : U) ∉ R := fun mem => done ⟨_,mem,can⟩
    refine ⟨?_,h.2⟩
    change fillBits U z a = true
    rw [fillBits,dite_eq_left h.2,← hz _ read]
    simpa only [openSites,mem_ofPred_eq,fillBits,dite_eq_left h.2] using h.1
  obtain ⟨beg,steps⟩ := walk
  induction steps with
  | refl =>
    intro z hz
    exact .refl (known beg (fun _ _ => Or.inl (by simp [col])) z hz)
  | @tail a b _ e ih =>
    intro z hz
    refine (ih z hz).tail e.1 (known e.2 ?_ z hz)
    intro w hw
    by_cases near : (b.1-k).natAbs ≤ r
    · exact Or.inl near
    have ba := adjacent_latticeDist_le_one (adjacent_symm e.1)
    have far : (b.1-k).natAbs ≤ latticeDist b c := by
      have h : (c.1-b.1).natAbs ≤ latticeDist b c := le_max_left _ _
      omega
    exact Or.inr ⟨a,ba,c,by have := latticeDist_triangle b a c; omega,
      (ih w hw).symm.mono inter_subset_left⟩

theorem column_explores {w h : ℕ} (r : ℕ) {k : ℤ} (lo : 0 ≤ k) (hi : k ≤ w) :
    Explores (rectRussoEvent w h) (columnQueries (axisRectangle 0 0 w h) r k) := by
  intro R x y yes no same
  by_contra done
  obtain ⟨a,b,left,right,path⟩ := yes
  obtain ⟨c,col,root⟩ := walk_meets_column path (left.trans_le lo) (by omega)
  have back := known_component done col root.symm y same
  have forth := known_component done col (root.symm.trans path) y same
  exact no ⟨a,b,left,right,back.symm.trans forth⟩

theorem query_far {U : Set Site} (finite : U.Finite) {p : Icc (0:ℝ) 1}
    (pc : p ≤ critical) (i : U) {r : ℕ} {k : ℤ} (far : r < (i.val.1-k).natAbs) :
    (colorsOnLaw U p).real (columnQueries U r k i) ≤
      9 * (siteLaw critical).real (fullPlaneArm 0 r) := by
  let : Finite U := finite.to_subtype
  let : Fintype (boxAround i.val 1) := (finite_boxAround i.val 1).fintype
  let arm := fun v : boxAround i.val 1 => fullPlaneArm v.val r
  have sub : readColors U ⁻¹' columnQueries U r k i ⊆ ⋃ v, arm v := by
    intro ω h
    obtain ⟨v,hv,b,hb,path⟩ := Or.resolve_left h far.not_ge
    refine mem_iUnion.mpr ⟨⟨v,hv⟩,b,hb,path.mono ?_⟩
    intro a ha
    change fillBits U (readColors U ω) a = true at ha
    change ω a = true
    by_cases aU : a ∈ U <;> simp [fillBits,aU,readColors] at ha
    exact ha
  have bound (v : boxAround i.val 1) :
      (siteLaw p).real (arm v) ≤ (siteLaw critical).real (fullPlaneArm 0 r) := by
    dsimp [arm]
    rw [fullPlaneArm_measureReal_eq_origin]
    apply siteLaw_real_mono_of_increasing pc (measurableSet_fullPlaneArm ..)
    rintro a b ⟨t,dist,path⟩ mono
    exact ⟨t,dist,path.mono (fun x hx => mono x hx)⟩
  rw [← (measurePreserving_readColors U p).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le arm)).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Set.fintypeCard_eq_ncard, ncard_boxAround]
  norm_num

private def column {N : ℕ} (r : ℕ) (j : Fin N) : ℤ := ↑((2*r+1)*j.val)

private theorem far_except_one {N : ℕ} (big : 0 < N) (r : ℕ) (x : ℤ) :
    ∃ j : Fin N, ∀ k : Fin N, k ≠ j → r < (x-column r k).natAbs := by
  by_cases near : ∃ j : Fin N, (x-column r j).natAbs ≤ r
  · obtain ⟨j,hj⟩ := near
    refine ⟨j,?_⟩
    intro k neq
    have gap {a b : Fin N} (h : a < b) : column r a + (2*(r:ℤ)+1) ≤ column r b := by
      have m := Nat.mul_le_mul_left (2*r+1) (show a.val+1 ≤ b.val from h)
      rw [Nat.mul_add,Nat.mul_one] at m
      unfold column
      omega
    rcases lt_or_gt_of_ne neq with h|h
    · have := gap h
      omega
    · have := gap h
      omega
  · exact ⟨⟨0,big⟩,fun k _ => lt_of_not_ge (fun h => near ⟨k,h⟩)⟩

private theorem average_query {U : Set Site} (finite : U.Finite) {p : Icc (0:ℝ) 1}
    (pc : p ≤ critical) (i : U) {N : ℕ} (big : 0 < N) (r : ℕ) :
    ∑ k : Fin N, (colorsOnLaw U p).real (columnQueries U r (column r k) i) ≤
      1 + (N:ℝ) * (9 * (siteLaw critical).real (fullPlaneArm 0 r)) := by
  obtain ⟨j,far⟩ := far_except_one big r i.val.1
  let c := 9 * (siteLaw critical).real (fullPlaneArm 0 r)
  calc
    _ ≤ ∑ k : Fin N, ((if k = j then (1:ℝ) else 0) + c) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs with h
      · exact measureReal_le_one.trans (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) measureReal_nonneg))
      · rw [zero_add]
        exact query_far finite pc i (far k h)
    _ = _ := by simp [Finset.sum_add_distrib,c]

/-- Summing the OSSS inequalities for N separate columns of a rectangle.
All pivotal probabilities here are those of the original crossing event. -/
theorem column_pivotal_bound {p : Icc (0:ℝ) 1} (pc : p ≤ critical)
    {N : ℕ} (big : 0 < N) (r : ℕ) {w h : ℕ} (width : (2*r+1)*N ≤ w) :
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    let m := (siteLaw p).real (horizontalRect 0 0 w h)
    (N:ℝ) * (m * (1-m)) ≤
      (1 + (N:ℝ) * (9 * (siteLaw critical).real (fullPlaneArm 0 r))) *
      ∑ i : axisRectangle 0 0 w h, rectPivotalProbability p w h i.val := by
  let U := axisRectangle 0 0 w h
  let : Fintype U := (axisRectangle_finite 0 0 w h).fintype
  let m := (siteLaw p).real (horizontalRect 0 0 w h)
  let q := fun (k : Fin N) (i : U) =>
    (colorsOnLaw U p).real (columnQueries U r (column r k) i)
  let piv := fun i : U => rectPivotalProbability p w h i.val
  have step (k : Fin N) : m * (1-m) ≤ ∑ i : U, q k i * piv i := by
    have lo : 0 ≤ column r k := Int.natCast_nonneg _
    have hi : column r k ≤ w := by
      unfold column
      exact_mod_cast (Nat.mul_le_mul_left (2*r+1) k.isLt.le).trans width
    have b := finite_osss p (column_explores (w:=w) (h:=h) r lo hi)
    rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at b
    dsimp only [m,piv]
    simp only [rectProb_eq_finite,rectPivotalProbability_eq_finite]
    exact b
  have all := Finset.sum_le_sum (s := Finset.univ) (fun k _ => step k)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Finset.sum_comm] at all
  refine all.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (average_query (axisRectangle_finite ..) pc i big r)
    measureReal_nonneg

#print axioms column_explores
#print axioms query_far
#print axioms column_pivotal_bound
end KiwiLean.R404.Triangular.RectPivotal
