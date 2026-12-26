import KiwiLean.R404.QuadEnds
import KiwiLean.R404.QuadFourGap

/-! The angular triples converge on the full sequence
when both almost-complete boundary runs have limiting physical
endpoint heights. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate
namespace Square
def Height (w : Bool) (l h : ℕ → ℤ) := ∃ a b : ℝ,
  Tendsto (fun n => (((l n-1+rise w:ℤ):ℝ)/lengthScale n)) atTop (𝓝 a) ∧
  Tendsto (fun n => (((h n+rise w:ℤ):ℝ)/lengthScale n)) atTop (𝓝 b)

theorem angle_lim {D : ∀ n, Pointed (sites n)} {x : ℕ → ℝ} {a b : ℂ}
    (base : Tendsto (fun n => (D n).project ((D n).edge 0)) atTop (𝓝 a))
    (endpt : Tendsto (fun n => (D n).project ((D n).edge (x n))) atTop (𝓝 b))
    (between : ∀ᶠ n in atTop, 1/2 ≤ x n ∧ x n+1/2 ≤ 2*π) :
    ∃ r, Tendsto x atTop (𝓝 r) := by
  have one : ‖a‖ = 1 := tendsto_nhds_unique base.norm (tendsto_const_nhds.congr fun n => by
    rw [Pointed.edge_project,norm_mul,(D n).unit,Boundary.unit,mul_one])
  apply real_limit (d:=a⁻¹*b) _ between
  apply ((base.inv₀ (norm_ne_zero_iff.mp (one.trans_ne one_ne_zero))).mul endpt).congr
  intro n
  rw [Pointed.edge_project,at_zero,mul_one]
  exact (D n).relative_edge (x n)

theorem order_limit {D : ∀ n, Pointed (sites n)} {z : ℕ → Triple} {l h u v : ℕ → ℤ}
    (eq : ∀ n, (D n).toDiskMap = charts n)
    (w : Height true l h) (e : Height false u v)
    (good : ∀ᶠ n in atTop, Run true n (l n) (h n) ∧ Run false n (u n) (v n) ∧
      Arc.Marks (sites n) (column true n (l n) (h n)) (column false n (u n) (v n)) (D n) (z n))
    (gap : ∀ᶠ n in atTop, Gap (z n) (5/4)) :
    ∃ a, Spaced a ∧ Tendsto z atTop (𝓝 a) := by
  let f := fun i n => (D n).edge (z n i)
  let p := fun n => (D n).edge 0
  obtain ⟨_,_,wl,wh⟩ := w
  obtain ⟨_,_,el,eh⟩ := e
  have west := endpoints (p:=p) (q:=f 0) wl wh (good.mono fun _ i => i.1)
    (good.mono fun _ i => i.2.2.a) (good.mono fun _ i => i.2.2.b)
  have east := endpoints (p:=f 1) (q:=f 2) el eh (good.mono fun _ i => i.2.1)
    (good.mono fun _ i => i.2.2.c) (good.mono fun _ i => i.2.2.d)
  have space (n) (x y : ℝ) (low : 5/4 ≤ y-x)
      (high : y-x ≤ 2*π-15/4) : (D n).edge x ≠ (D n).edge y ∧
      conj ((charts n).project ((D n).edge x)) * (charts n).project ((D n).edge y) ∈ minor := by
    rw [← eq n]
    refine ⟨?_,short low high (D n)⟩
    exact fun m => (show x ≠ y by linarith) ((D n).edge_inj (a:=x) (b:=y) (by linarith)
      ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ m)

  have westOK := gap.mono fun n h => space n 0 (z n 0)
    (by linarith only [h.start]) (by linarith only [h.next,h.last,h.endpt])
  have eastOK := gap.mono fun n h => space n (z n 1) (z n 2)
    (by linarith only [h.last]) (by linarith only [h.start,h.next,h.endpt])
  obtain ⟨_,_,a,b⟩ := west (westOK.mono fun _ h => h.1) (westOK.mono fun _ h => h.2)
  obtain ⟨_,_,c,d⟩ := east (eastOK.mono fun _ h => h.1) (eastOK.mono fun _ h => h.2)
  simp only [← eq,p,f] at a b c d
  have limits (i : Fin 3) : ∃ t, Tendsto (fun n => z n i) atTop (𝓝 t) := by
    have bet := gap.mono fun n h => h.bounds (by norm_num) i
    fin_cases i
    · exact angle_lim a b bet
    · exact angle_lim a c bet
    exact angle_lim a d bet
  choose t lim using limits
  have st : 5/4 ≤ t 0 := ge_of_tendsto (lim 0) (gap.mono fun _ h => h.start)
  have next : t 0+5/4 ≤ t 1 := le_of_tendsto_of_tendsto ((lim 0).add_const (5/4))
    (lim 1) (gap.mono fun _ h => h.next)
  have last : t 1+5/4 ≤ t 2 := le_of_tendsto_of_tendsto ((lim 1).add_const (5/4))
    (lim 2) (gap.mono fun _ h => h.last)
  have endpt : t 2+5/4 ≤ 2*π := le_of_tendsto ((lim 2).add_const (5/4))
    (gap.mono fun _ h => h.endpt)
  refine ⟨t,?_,tendsto_pi_nhds.mpr lim⟩
  constructor <;> linarith only [st,next,last,endpt]

#print axioms order_limit
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
