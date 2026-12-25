import KiwiLean.R404.Dec25CorridorDisintegrate
import KiwiLean.R404.Dec25CorridorPaintedDomain

/-! The exact random-assignment paint law, tested simultaneously on a
raw condition and an arbitrary observation after painting. The raw
condition and painted observation may share *all* off-center bits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Corridor
open scoped ENNReal Classical BigOperators

theorem fixedCoat_reads (A:Finset Site)(s:ℕ)(σ:A→Bool){E:Set Config}{T:Set Site}
    (r:ReadsColors T E):ReadsColors (T \ (A:Set Site)) (fixedCoat A s σ ⁻¹' E):=by
  intro u v eq
  apply r
  intro z hz
  by_cases out:z∈paintExterior A s
  · have off:z∉A:=fun iz=>out z iz (by simp [boxAround,latticeDist_self])
    simp only [fixedCoat,ite_eq_left out,eq ⟨hz,off⟩]
  · simp only [fixedCoat,ite_eq_right out]

theorem actual_center_paint_law (p:Set.Icc (0:ℝ) 1)(hp:(p:ℝ)=1/2)
    (A:Finset Site)(s:ℕ){C E:Set Config}{U T:Set Site}
    (uf:U.Finite)(tf:T.Finite)(free:Disjoint (A:Set Site) U)
    (raw:ReadsColors U C)(obs:ReadsColors T E):
    (siteLaw p).real (C∩((fun u=>fixedCoat A s (A.restrict u) u) ⁻¹' E)) =
      (1/2:ℝ)^A.card * ∑σ:A→Bool,(siteLaw p).real (C∩(fixedCoat A s σ ⁻¹' E)):=by
  let V:=U∪(T \ (A:Set Site))
  let G (σ:A→Bool):= C ∩ fixedCoat A s σ ⁻¹' E
  have inc (σ:A→Bool):ReadsColors V (G σ):=by
    intro u v eq
    exact and_congr (raw (eq.mono subset_union_left))
      (fixedCoat_reads A s σ obs (eq.mono subset_union_right))
  have small : V.Finite:=uf.union (tf.subset sdiff_subset)
  have miss: Disjoint (A:Set Site) V :=by
    apply disjoint_left.mpr
    intro x h z
    rcases z with zu|zt
    · exact disjoint_left.mp free h zu
    · exact zt.2 h
  exact uniform_center_mixture p hp A G (fun _=>V) (fun _=>small) (fun _=>miss) inc

#print axioms actual_center_paint_law
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
end
