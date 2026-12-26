import KiwiLean.R404.DriveArcGuard

/-! Recover the endpoint lifts of an arbitrary west subsegment.
The two physical junctions have convergent angles in the east-cut
chart. Sorting their lifts preserves convergence even at a collapsed
limiting segment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem junction_lift {E : ∀ n, Pointed (sites n)} {v : ℂ}
    (eq : ∀ n, (E n).toDiskMap = charts n)
    (dir : Tendsto (fun n => (E n).d) atTop (𝓝 v))
    {j : ℕ → ℤ} {s : ℝ} {a : ℕ → ℝ}
    (lim : Tendsto (fun n => (((j n + rise true:ℤ):ℝ) / lengthScale n)) atTop (𝓝 s))
    (ok : ∀ᶠ n in atTop, (E n).edge (a n) ∈ triangle true n (j n) ∧
      1/2 ≤ a n ∧ a n + 1/2 ≤ 2*π) : ∃ t, Tendsto a atTop (𝓝 t) := by
  obtain ⟨z,hz⟩ := chart_limit (z:=fun n => (E n).edge (a n))
    (Eventually.of_forall fun n => frontier_subset_closure ((E n).edge_mem _))
    (at_mark lim (ok.mono fun _ h => h.1))
  have norm : ‖v‖ = 1 :=
    tendsto_nhds_unique dir.norm (tendsto_const_nhds.congr fun n => (E n).unit.symm)
  apply real_limit (d:=v⁻¹*z) _ (ok.mono fun _ h => h.2)
  apply ((dir.inv₀ (norm_ne_zero_iff.mp (norm.trans_ne one_ne_zero))).mul hz).congr
  intro n
  rw [← eq n]
  exact (E n).relative_edge (a n)

def EndsAt {n : ℕ} (E : Pointed (sites n)) (l h : ℤ) (a b : ℝ) :=
  Arc.Ends E (unionTiles (column true n l h))
    (unionTiles ((sites n)ᶜ \ column true n l h)) a b

theorem ordered {l h : ℕ → ℤ} (heights : Height true l h)
    (run : ∀ᶠ n in atTop, Run true n (l n) (h n))
    {E : ∀ n, Pointed (sites n)} {v : ℂ} {a b : ℕ → ℝ}
    (eq : ∀ n, (E n).toDiskMap = charts n)
    (dir : Tendsto (fun n => (E n).d) atTop (𝓝 v))
    (good : ∀ᶠ n in atTop, EndsAt (E n) (l n) (h n) (a n) (b n) ∧
      1/2 ≤ a n ∧ b n+1/2 ≤ 2*π) :
    ∃ r t, Tendsto a atTop (𝓝 r) ∧ Tendsto b atTop (𝓝 t) := by
  let L n := triangle true n (l n-1)
  let H n := triangle true n (h n)
  let pred n := (E n).edge (a n) ∈ L n
  let X n := if pred n then a n else b n
  let Y n := if pred n then b n else a n
  have data : ∀ᶠ n in atTop, ((E n).edge (X n) ∈ L n ∧ (E n).edge (Y n) ∈ H n) ∧
      (1/2 ≤ X n ∧ X n + 1/2 ≤ 2*π) ∧ (1/2 ≤ Y n ∧ Y n + 1/2 ≤ 2*π) := by
    filter_upwards [run,good] with n ok pair
    obtain ⟨ends,lo,hi⟩ := pair
    have order := ends.order
    have ne : (E n).edge (a n) ≠ (E n).edge (b n) :=
      fun q => order.ne ((E n).edge_inj (a:=a n) (b:=b n) (by linarith)
        (left_mem_Icc.mpr order.le) (right_mem_Icc.mpr order.le) q)
    have one := ok.junction ⟨(E n).edge_mem _,ends.first⟩
    have two := ok.junction ⟨(E n).edge_mem _,ends.last⟩
    unfold X Y pred
    split
    · next yes =>
      have m := two.resolve_left fun z => ne (unique _ _ _ yes z)
      exact ⟨⟨yes,m⟩,⟨lo,by linarith⟩,by linarith,hi⟩
    next no =>
      have m := one.resolve_left no
      have j := two.resolve_right fun z => ne (unique _ _ _ m z)
      exact ⟨⟨j,m⟩,⟨by linarith,hi⟩,lo,by linarith⟩
  obtain ⟨_,_,lo,hi⟩ := heights
  obtain ⟨x,tx⟩ := junction_lift eq dir (j:=fun n => l n - 1) (a:=X) lo
    (data.mono fun _ h => ⟨h.1.1,h.2.1⟩)
  obtain ⟨y,ty⟩ := junction_lift eq dir (j:=h) (a:=Y) hi
    (data.mono fun _ h => ⟨h.1.2,h.2.2⟩)
  refine ⟨min x y,max x y,(tx.min ty).congr' ?_,(tx.max ty).congr' ?_⟩
  · filter_upwards [good] with n hn
    unfold X Y
    split
    · exact min_eq_left hn.1.order.le
    exact min_eq_right hn.1.order.le
  filter_upwards [good] with n hn
  unfold X Y
  split
  · exact max_eq_right hn.1.order.le
  exact max_eq_left hn.1.order.le

#print axioms ordered

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
