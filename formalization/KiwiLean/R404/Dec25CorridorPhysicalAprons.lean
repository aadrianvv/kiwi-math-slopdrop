import KiwiLean.R404.Dec25CorridorOuterNonresonance
import KiwiLean.R404.Dec25CorridorOuterShoulders

/-! For every prescribed macroscopic outer radius the SAME cofinal set of
coarse parameters works for every tuple length. For almost every tuple
the outer rim and every actual paint square have a fixed macroscopic
clearance simultaneously, with arbitrarily many additional integer
layers. This is the order of quantifiers of the ranked annular test. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter MeasureTheory
open scoped Topology Classical

theorem physical_paint_aprons {e:ℝ}(ep:0<e):
    ∃ Z:Set ℝ,Z.Countable ∧ ∀ γ∉Z,∀ k:ℕ,∀ᵐ y:Fin k→ℝ×ℝ,
    ∀ (R K:ℕ→ℝ)(_rp:∀n,0<R n)(_kp:∀n,0<K n),Tendsto R atTop atTop → Tendsto K atTop atTop →
    Tendsto (fun n=>K n/R n) atTop (𝓝 γ) → ∀ A:ℕ,
    ∃ b:ℝ,0<b ∧ ∀ δ∈Ioo (0:ℝ) b,∀ᶠ n in atTop,∀i j:Fin k,
    let distN:=latticeDist (latticeFloorSite (K n) (y i)) (latticeFloorSite (K n) (y j))
    let collar:=⌊δ*R n⌋₊+⌊b*R n⌋₊+A
    (γ*dist (y i) (y j)<e → distN+collar<max 1 ⌊e*R n⌋₊) ∧
    (e<γ*dist (y i) (y j) → max 1 ⌊e*R n⌋₊+collar<distN) ∧
    (γ*dist (y i) (y j)≠e):=by
  obtain ⟨Z,ct,nonres⟩:=outer_nonresonance ep
  refine ⟨Z,ct,fun γ gn k=>?_⟩
  filter_upwards [nonres γ gn k] with y uniform
  intro R K rp kp ri ki ratio A
  let W:=Fin k×Fin k
  let d:W→ℝ:=fun x=>γ*dist (y x.1) (y x.2)
  let D:W→ℕ→ℕ:=fun x n=>latticeDist (latticeFloorSite (K n) (y x.1)) (latticeFloorSite (K n) (y x.2))
  have dl:∀x,Tendsto (fun n=>(D x n:ℝ)/R n) atTop (𝓝 (d x)):=fun x=>
    moving_center_distance R K rp kp ki ratio (y x.1) (y x.2)
  have lim:=physical_floor_ratio R rp ri ep.le
  obtain ⟨b,hb,thick⟩:=all_outer_shoulders R rp ri D d _ dl lim (fun x=>uniform x.1 x.2) A
  have large:Tendsto (fun n=>e*R n) atTop atTop:=(tendsto_const_mul_atTop_of_pos ep).mpr ri
  refine ⟨b,hb,fun δ hδ=>?_⟩
  filter_upwards [thick δ hδ,large.eventually (eventually_ge_atTop (1:ℝ))] with n ok nn
  intro i j
  have big:= (Nat.one_le_floor_iff _).mpr nn
  simp only [max_eq_right big]
  obtain ⟨lo,hi⟩:=ok (i,j)
  exact ⟨fun h=>by simpa only [add_assoc] using lo h,fun h=>by simpa only [add_assoc] using hi h,uniform i j⟩

#print axioms physical_paint_aprons
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

