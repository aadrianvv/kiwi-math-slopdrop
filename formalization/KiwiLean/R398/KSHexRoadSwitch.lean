import KiwiLean.R398.KSHexBoxRoads
import KiwiLean.R398.KSHexChartRoads
import KiwiLean.R398.KSHexPositioned
import KiwiLean.R398.KSHexCorridorArm
import KiwiLean.R398.KSRelabel

/-!
# Switching with a geometrically chosen offset

The offset is chosen independently of the random configuration.
One monochromatic lane suffices, so the subsequent estimates by
either-color probabilities do not lose any additional factor.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

namespace Anchors

variable {V : Set Site} {D : Pointed V} {z : Triple} {t : ℝ} {i : ℕ} {A : Anchors V}
variable [Finite V] {m n : Mid}

theorem roads_bound (dom : Domain V) (hm : A.Good m) (hn : A.Good n)
    (P : Probe (graph V) (middleVertex hm.1) (middleVertex hn.1)) (p : Fin 3 ≃ Fin 3)
    {near far : Site → Prop}
    (roads : Roads P.sites (A.vertex (p 0)) (A.vertex (p 1)) near far) :
    ‖A.F (point m)-A.F (point n)‖ ≤ 2*(siteLaw critical).real (LaneArm V near far) := by
  obtain ⟨good,es,corridor,route,off⟩ := roads
  obtain ⟨r,aux⟩ := global_route dom hm.1 (A.active (p 2))
  rw [A.F_value hm,A.F_value hn]
  exact (observable_switch_bound_permute (A.geometry hm) (A.geometry hn) P p aux SC.tau_unit).trans
    (mul_le_mul_of_nonneg_left (twoHitProbability_le_laneArm dom corridor route off) (by norm_num))

theorem Positioned.box (pos : A.Positioned D z) (dom : Domain V) : SC.BoxComparison V A.F := by
  intro l d lp wide w room u v hu hv left right
  obtain ⟨m,hm,rfl⟩ := A.interior_mid hu
  obtain ⟨n,hn,rfl⟩ := A.interior_mid hv
  obtain ⟨P,c,a,b,ap,ab,ratio,roads⟩ := interior_roads D (A.active 0) (A.active 1)
    hm.1 hn.1 ⟨_,(pos 0).symm⟩ ⟨_,(pos 1).symm⟩ lp wide room left right
  refine ⟨c,a,b,ap,ab,ratio,(roads_bound dom hm hn P (Equiv.refl _) roads).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine MeasureTheory.measureReal_mono ?_
  rintro ω ⟨x,y,hx,hy,path⟩
  exact Or.inl ⟨x,hx,y,hy,path.mono inter_subset_left⟩

theorem Positioned.chart (pos : A.Positioned D z) (dom : Domain V) (w : SC.Wide z)
    (fine : localError tileConstant holder V ≤ radius V ^ (-Crosscut.exponent))
    (small : localError tileConstant holder V ≤ 1/1000) : SC.ChartComparison D z A.F := by
  intro h low tiny u hu i t mid arc close
  obtain ⟨m,hm,rfl⟩ := A.interior_mid hu
  obtain ⟨n,hn,eq⟩ := pos.arc_mid w mid arc
  obtain ⟨j,fa,fb⟩ := distant_marks w t
  let p := Equiv.addLeft j
  have a : p 0 = j := add_zero _
  have b : p 1 = j+1 := rfl
  obtain ⟨P,roads⟩ := chart_roads D (A.active j) (A.active (j+1)) hm.1 hn.1
    (pos j) (pos (j+1)) fa fb small (fine.trans low) tiny close eq
  have cmp := roads_bound (near := fun x => SC.chartCoord D t x ≤ 4*h)
    (far := fun x => 1/100 ≤ SC.chartCoord D t x) dom hm hn P p
    (by rw [a,b];exact roads)
  rw [eq] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left
    (MeasureTheory.measureReal_mono subset_union_left) (by norm_num))

end Anchors
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
