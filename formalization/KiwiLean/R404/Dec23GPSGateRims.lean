import KiwiLean.R404.Dec23GPSCommonTerminalGraph

/-! No assumption that the interior of a terminal has small pivotal mass.
A macroscopic component entering any small gate crosses its *inner edge
rim* somewhere, even if a switch lies deep inside that gate. This is
why only finitely many thin deterministic boundary strips must be
protected from marked points during the switch surgery. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap

def innerRim (A:Set Site):Set Site:={x|x∈A ∧ ∃y,adjacent x y ∧ y∉A}

theorem exit_rim {U A:Set Site} {x y:Site} (W:Walk U x y) (inside:x∈A) (outside:y∉A):
    ∃v∈innerRim A,Walk U x v:=by
  by_contra absent
  have locked {p:Site} (walk:ReflTransGen (fun z k=>adjacent z k ∧ k∈U) x p):p∈A:=by
    induction walk with
    | refl=>exact inside
    | @tail a b prev next ih=>
      by_contra neg
      exact absent ⟨a,⟨ih,b,next.1,neg⟩,W.1,prev⟩
  exact outside (locked W.2)

/-- The common-root formulation does not take a separate pairwise path
for each pair of cells. Diameter bounds are needed only to make sure
that a reported component leaves each occupied terminal somewhere. -/
theorem common_rims {I:Type*} (U:Set Site) (A:I→Set Site) (i j:I)
    (escapes:∀k,∀a∈A i,∀b∈A j,¬(a∈A k ∧ b∈A k)):
    common U A↔common U (fun k=>innerRim (A k)):=by
  constructor
  · rintro ⟨x,hx,H⟩;refine ⟨x,hx,?_⟩;intro k
    obtain ⟨a,ma,xa⟩:=H i
    obtain ⟨b,mb,xb⟩:=H j
    obtain ⟨z,hz,xz⟩:=H k
    have out:∃y,y∉A k ∧ Walk U x y:=by
      by_cases inside:a∈A k
      · exact ⟨b,fun h=>escapes k a ma b mb ⟨inside,h⟩,xb⟩
      · exact ⟨a,inside,xa⟩
    obtain ⟨y,no,xy⟩:=out
    obtain ⟨v,hv,go⟩:=exit_rim (xz.symm.trans xy) hz no
    exact ⟨v,hv,xz.trans go⟩
  · rintro ⟨x,hx,H⟩;refine ⟨x,hx,?_⟩;intro k
    obtain ⟨z,mem,reach⟩:=H k;exact ⟨z,mem.1,reach⟩

theorem rim_of_levels {f:Site→ℝ} {a L:ℝ} (step:∀x y,adjacent x y→|f x-f y|≤L)
    {x:Site} (mem:x∈innerRim {z|f z<a}):|f x-a|≤L:=by
  obtain ⟨inner,y,edge,outer⟩:=mem
  have ineq:f x<a:=inner;have o:a≤f y:=le_of_not_gt outer
  rw [abs_of_nonpos (sub_nonpos.mpr ineq.le)]
  linarith only [(abs_le.mp (step x y edge)).1,o]

theorem far_from_rim {f:Site→ℝ} {a L H:ℝ} (lo:0≤L)
    (lip:∀x y,|f x-f y|≤L*(latticeDist x y:ℝ)) (step:∀x y,adjacent x y→|f x-f y|≤H)
    {r:ℕ} {u:Site} (far:L*(r:ℝ)+H < |f u-a|):
    ∀x∈innerRim {z|f z<a},r≤latticeDist u x:=by
  intro x rim
  by_contra! small
  have one:|f u-a|≤|f u-f x|+|f x-a|:=by
    simpa only [Real.dist_eq] using dist_triangle (f u) (f x) a
  exact far.not_ge (one.trans (add_le_add ((lip _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast small.le) lo)) (rim_of_levels step rim)))

#print axioms common_rims
#print axioms far_from_rim
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
