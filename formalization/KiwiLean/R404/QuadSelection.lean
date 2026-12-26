import KiwiLean.R404.QuadOpposite
import KiwiLean.R404.QuadArcPair

/-! Opposite runs in the rhombus realize the original open
crossing exactly. The angular mark choices remain arbitrary
when a run is empty. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def crossing (n : ℕ) (l h u v : ℤ) :=
  (Quad.mk (sites n) (domain n) (shore true n l h) (shore false n u v) 0).event

theorem select (n : ℕ) (l h u v : ℤ) :
    ∃ (D : Pointed (sites n)) (z : Triple), D.toDiskMap = charts n ∧
      (Run true n l h → Run false n u v →
        Arc.Marks (sites n) (column true n l h) (column false n u v) D z) := by
  let E : Pointed (sites n) := ⟨charts n,1,norm_one⟩
  by_cases a : Run true n l h ∧ Run false n u v
  · obtain ⟨D,z,eq,marks⟩ := a.1.wall.pair a.2.wall (apart _ _ _ _ _) E
    exact ⟨D,z,eq,fun _ _ => marks⟩
  exact ⟨E,0,rfl,fun x y => (a ⟨x,y⟩).elim⟩

theorem realize {n : ℕ} {l h u v : ℤ} {D : Pointed (sites n)} {z : Triple}
    (a : Run true n l h) (b : Run false n u v)
    (m : Arc.Marks (sites n) (column true n l h) (column false n u v) D z) :
    (D.quad (domain n) z).event = crossing n l h u v := by
  have left (x) (s : x ∈ sites n) :
      x ∈ (D.quad (domain n) z).source ↔ x ∈ shore true n l h := by
    rw [← a.read s]
    exact exists_congr fun _ => and_congr_right (fun e => (m.first e).symm)
  have right (x) (s : x ∈ sites n) :
      x ∈ (D.quad (domain n) z).target ↔ x ∈ shore false n u v := by
    rw [← b.read s]
    exact exists_congr fun _ => and_congr_right (fun e => (m.second e).symm)
  ext ω
  constructor
  · rintro ⟨x,hx,y,hy,p⟩
    exact ⟨x,(left x p.1.2).mp hx,y,(right y p.target_mem.2).mp hy,p⟩
  rintro ⟨x,hx,y,hy,p⟩
  exact ⟨x,(left x p.1.2).mpr hx,y,(right y p.target_mem.2).mpr hy,p⟩

#print axioms realize
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
