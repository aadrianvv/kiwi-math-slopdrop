import KiwiLean.S0012.Tree
import KiwiLean.S0012.DimensionLocal
import KiwiLean.S0012.DimensionAffinity
import Mathlib.Tactic

/-! Finite legal Ulam levels and their genuine Borel cylinder partition in
the boundary space. The tree is an actual child-count table. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def level (T : Tree) : ℕ → Finset Address
  | 0 => {[]}
  | n+1 => (level T n).biUnion fun v => (Finset.range (T v)).image fun i => v++[i]

theorem mem_level (T : Tree) (n : ℕ) (v : Address) : v∈level T n ↔ v.length=n ∧ Legal T v := by
  induction n generalizing v with
  | zero => cases v <;> simp [level]
  | succ n ih =>
    simp only [level,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨u,hu,i,hi,rfl⟩
      obtain ⟨hLen,hLeg⟩ := (ih u).mp hu
      refine ⟨by simp [hLen],(legal_append T u [i]).mpr ⟨hLeg,?_⟩⟩
      simpa [below] using hi
    · rintro ⟨hLen,hLeg⟩
      have hn : v≠[] := by intro h; simp [h] at hLen
      let u := v.dropLast
      let i := v.getLast hn
      have hv : u++[i]=v := List.dropLast_append_getLast hn
      have hu : u.length=n := by
        have H := congrArg List.length hv
        simp [hLen] at H
        omega
      have hh := (legal_append T u [i]).mp (hv.symm ▸ hLeg)
      exact ⟨u,(ih u).mpr ⟨hu,hh.1⟩,i,by simpa [below] using hh.2,hv⟩

/-- The actual cone defined by a finite address. Illegal ones are not used in
a tree's level cover; empty cones in the ambient space are allowed. -/
def addressCone (v : Address) : Set BoundaryRay :=
  {x | rayPrefix x.seq v.length = v}

theorem rayPrefix_eq_iff (x y : BoundaryRay) (n : ℕ) :
    rayPrefix x.seq n = rayPrefix y.seq n ↔ x∈rayCylinder y n := by
  unfold rayPrefix rayCylinder
  rw [List.ofFn_inj]
  constructor
  · intro h i hi; exact congrFun h ⟨i,hi⟩
  · intro h; funext i; exact h i i.isLt

theorem addressCone_eq_cylinder {v : Address} {x : BoundaryRay} (hx : x∈addressCone v) :
    addressCone v = rayCylinder x v.length := by
  ext y
  change rayPrefix y.seq v.length = v ↔ _
  change rayPrefix x.seq v.length = v at hx
  constructor
  · intro h; exact (rayPrefix_eq_iff y x _).mp (h.trans hx.symm)
  · intro h; exact ((rayPrefix_eq_iff y x _).mpr h).trans hx

theorem measurable_addressCone (v : Address) : MeasurableSet (addressCone v) := by
  by_cases h : (addressCone v).Nonempty
  · obtain ⟨x,hx⟩:=h; rw [addressCone_eq_cylinder hx]; exact measurable_rayCylinder _ _
  · rw [not_nonempty_iff_eq_empty.mp h]; exact MeasurableSet.empty

theorem addressCone_ediam (v : Address) :
    Metric.ediam (addressCone v) ≤ ENNReal.ofReal (Real.exp (-(v.length:ℝ))) := by
  by_cases h : (addressCone v).Nonempty
  · obtain ⟨x,hx⟩:=h; rw [addressCone_eq_cylinder hx]; exact rayCylinder_ediam _ _
  · rw [not_nonempty_iff_eq_empty.mp h,ediam_empty]; exact bot_le

def treeBoundary (T : Tree) : Set BoundaryRay := {x | LegalRay T x.seq}

theorem treeBoundary_level (T : Tree) (n : ℕ) : treeBoundary T ⊆ ⋃ v : level T n, addressCone v.val := by
  intro x hx
  have h : rayPrefix x.seq n ∈ level T n := (mem_level T n _).mpr ⟨prefix_length _ _,hx n⟩
  refine mem_iUnion.mpr ⟨⟨rayPrefix x.seq n,h⟩,?_⟩
  simp [addressCone]

theorem treeBoundary_eq (T : Tree) : treeBoundary T = ⋂ n : ℕ, ⋃ v : level T n, addressCone v.val := by
  ext x
  constructor
  · intro hx; exact mem_iInter.mpr fun n => treeBoundary_level T n hx
  · intro hx n
    obtain ⟨v,hv⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨hn,hl⟩ := (mem_level T n v.val).mp v.property
    change rayPrefix x.seq v.val.length=v.val at hv
    rw [hn] at hv
    rwa [hv]

theorem measurable_treeBoundary (T : Tree) : MeasurableSet (treeBoundary T) := by
  rw [treeBoundary_eq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun v => measurable_addressCone v.val

theorem level_cones_disjoint (T : Tree) (n : ℕ) : Pairwise (fun v w : level T n => Disjoint (addressCone v.val) (addressCone w.val)) := by
  intro v w h
  apply Set.disjoint_left.mpr
  intro x hv hw
  have hvn := ((mem_level T n v.val).mp v.property).1
  have hwn := ((mem_level T n w.val).mp w.property).1
  change rayPrefix x.seq v.val.length=v.val at hv
  change rayPrefix x.seq w.val.length=w.val at hw
  rw [hvn] at hv; rw [hwn] at hw
  exact h (Subtype.ext (hv.symm.trans hw))

#print axioms mem_level
#print axioms treeBoundary_eq
#print axioms level_cones_disjoint
end
end KiwiLean.S0012
