import KiwiLean.R404.DiskAttach
import KiwiLean.R398.HalfRingBoxArm

/-! # The obstruction at a corner has vanishing probability

Any failure of inward extension forces a one-arm event starting in
a fixed neighborhood of one of four corners. This bound is uniform
in the inner radius below a fixed fraction of the outer radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open Nolin.Gates
open scoped Classical
open KiwiLean.R398.Arm

def corner (s : ℕ) (i : Bool × Bool) : Site :=
  (if i.1 then ((s:ℤ)+1) else -((s:ℤ)+1),if i.2 then ((s:ℤ)+1) else -((s:ℤ)+1))

private theorem corner_hit {s : ℕ} {x : Site} (rad : latticeDist 0 x = s+1)
    (miss : ¬min x.1.natAbs x.2.natAbs + 100 < s+1) :
    ∃ i, x ∈ boxAround (corner s i) 100 := by
  simp [latticeDist,siteRadius] at rad
  refine ⟨(decide (0 ≤ x.1),decide (0 ≤ x.2)),?_⟩
  simp [corner,boxAround,latticeDist,siteRadius]
  split_ifs <;> omega

theorem corner_small {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ℕ, ∀ {R : ℝ} {s : ℕ}, 2*((s:ℝ)+2+B) < R →
      ∃ E : Set Config, MeasurableSet E ∧ mass E ≤ ε ∧ radial R s ⊆ annulus R s ∪ E := by
  have ep : 0 < ε/8 := by positivity
  obtain ⟨k,_,white⟩ := critical_boxArm_small _ ep
  obtain ⟨l,_,black⟩ := critical_boxArmBlack_small _ ep
  let B := max (k*100) (l*100)
  refine ⟨B,fun {R s} space => ?_⟩
  let E (i) := BoxArm (corner s i) 100 B ∪ BoxArmBlack (corner s i) 100 B
  refine ⟨⋃ i, E i,MeasurableSet.iUnion fun _ => (boxArm_measurable ..).union
    (KiwiLean.R398.measurable_flipColors (boxArm_measurable ..)),?_,?_⟩
  · have cost (i) : mass (E i) ≤ ε/8 + ε/8 :=
      (measureReal_union_le ..).trans (add_le_add (white _ _ _ (by decide) (le_max_left ..))
        (black _ _ _ (by decide) (le_max_right ..)))
    apply ((measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun i _ => cost i)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    linarith
  rintro w ⟨A⟩
  by_cases margin : ∀ i, min (A.start i).1.natAbs (A.start i).2.natAbs + 100 < s+1
  · exact Or.inl (A.fill (by linarith) margin)
  push Not at margin
  obtain ⟨i,miss⟩ := margin
  obtain ⟨j,hj⟩ := corner_hit (A.rim i) (not_lt.mpr miss)
  have out : A.last i ∉ boxAround (corner s j) B := by
    intro h
    have d : latticeDist 0 (corner s j) = s+1 := by
      simp [corner,latticeDist,siteRadius]
      split_ifs <;> omega
    have m := (latticeDist_triangle 0 (corner s j) (A.last i)).trans
      (Nat.add_le_add (le_refl _) (show latticeDist _ _ ≤ B from h))
    rw [d] at m
    have f : (latticeDist 0 (A.last i) : ℝ) ≤ s+1+(B:ℝ) := by exact_mod_cast m
    linarith only [f,euclideanRadius_le_two_latticeDist_zero (A.last i),
      adjacent_euclideanRadius_le (A.edge i),A.far i,space]
  refine Or.inr (mem_iUnion.mpr ⟨j,?_⟩)
  cases eq : parityColor A.first i
  · exact Or.inr ⟨_,hj,_,out,(A.path i).mono fun _ hz => by
      change (!w _) = true
      rw [A.color i _ hz,eq];rfl⟩
  exact Or.inl ⟨_,hj,_,out,(A.path i).mono fun _ hz => (A.color i _ hz).trans eq⟩

#print axioms corner_small
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
