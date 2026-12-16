import KiwiLean.R398.CardyCoreTransport
import KiwiLean.R398.CardyCorrectedObservable

/-!
# The corrected derivative on the physical chart

The Cauchy correction uses the actual measurable anti-slope g.
The input here is stated in terms of an affine interpolation G
and local comparison to the discrete mid-edge observable F.
Neither a holomorphic approximant nor any disk crossing formula
is assumed in the interior data.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site}

structure Cells (D : Pointed V) (ξ E L : ℝ) (F G g : ℂ → ℂ) : Prop where
  cont : ContinuousOn G (zone D ξ)
  measurable : Measurable g
  cells : ∃ vertices : Set ℂ, vertices.Countable ∧ LocalAffineCells (zone D ξ) vertices G g
  support : ∀ w ∉ zone D ξ, g w = 0
  slope : ∀ w, ‖g w‖ ≤ E*(physical ξ (radius V))^(-ξ)
  fit : ∀ w ∈ closedBall (0:ℂ) 1, ∀ u, AtTile V (spot D ξ w) u →
    ∀ y ∈ sphere (spot D ξ w) (sample ξ (radius V)),
      ‖G y-G (spot D ξ w)-(y-spot D ξ w)*F u‖ ≤
        sample ξ (radius V)*(L*(sample ξ (radius V)/physical ξ (radius V))^ξ)

def corrected (D : Pointed V) (ξ : ℝ) (G g : ℂ → ℂ) (w : ℂ) :=
  deriv (cauchyCorrect G g) (spot D ξ w)

variable {D : Pointed V} {dom : Domain V} {z : Triple}
  {F G g : ℂ → ℂ} {ξ K E L : ℝ}

theorem side_le_correction (ξ : ℝ) : sidePower ξ ≤ ξ^2/4 := by
  unfold sidePower margin bias
  linarith only [sq_nonneg ξ]

theorem Cells.track (c : Cells D ξ E L F G g) (q : Budget ξ (radius V))
    (ep : 0 ≤ E) (lp : 0 ≤ L) :
    DiffContOnCl ℂ (corrected D ξ G g) (ball 0 1) ∧ Tracks D F (corrected D ξ G g) ξ (L+4*E) := by
  obtain ⟨vertices,count,cells⟩ := c.cells
  have B := corrected_observable_power (b := bias ξ) (c := 1) (T := 1)
    q.one q.pos q.sub (by unfold bias;linarith only [q.pos]) zero_lt_one lp ep zero_lt_one
    (core_open D.toDiskMap _) c.cont count c.measurable cells
  dsimp only at B
  simp only [one_mul,one_rpow,mul_one] at B
  obtain ⟨diff,bound⟩ := B (zone_upper D q) (fun w hw => c.support w
    (fun mem => hw (zone_upper D q mem))) c.slope
  have hol : DifferentiableOn ℂ (corrected D ξ G g) (closedBall 0 1) :=
    diff.comp (spot_regular D q) (fun _ hw => spot_zone D q hw)
  refine ⟨⟨hol.mono ball_subset_closedBall,by rw [closure_ball _ one_ne_zero];exact hol.continuousOn⟩,?_⟩
  intro w hw u e
  have cmp := bound (spot_circle D q hw) (c.fit w hw u e)
  exact cmp.trans (mul_le_mul_of_nonneg_left (power_compare q.one (side_le_correction ξ))
    (by positivity))

theorem Cells.comparison (c : Cells D ξ E L F G g) (q : Budget ξ (radius V))
    (ep : 0 ≤ E) (lp : 0 ≤ L) (kp : 0 ≤ K) (f : BoundaryControl D dom z F ξ K)
    (hz : Wide z) (mids : MidMarks D z) :
    Comparison z (corrected D ξ G g) (midQuad D dom z).prob (L+4*E+1)
      ((L+4*E+4*K)*radius V ^ (-sidePower ξ)) ((L+4*E+4*K)*radius V ^ (-innerPower ξ))
      (inset ξ (radius V)) := by
  obtain ⟨hol,track⟩ := c.track q ep lp
  exact f.transport q track (by positivity) kp hz mids hol

def Interpolated : Prop :=
  ∃ ξ K E L M : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < K ∧ 0 ≤ E ∧ 0 ≤ L ∧
    ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), M ≤ radius V → Budget ξ (radius V) →
      ∀ z : Triple, MidMarks D z → Window z →
        ∃ F G g, BoundaryControl D dom z F ξ K ∧ Cells D ξ E L F G g

theorem Interpolated.corrected (h : Interpolated) : Corrected := by
  obtain ⟨ξ,K,E,L,M,xp,xs,kp,ep,lp,get⟩ := h
  obtain ⟨R,large⟩ := eventually_atTop.mp (eventually_budget xp xs)
  refine ⟨sidePower ξ,innerPower ξ,insetPower ξ,L+4*E+4*K,L+4*E+1,max M R,
    inset_pos xp,half_lt_self (side_pos xp),inner_pos xp,by positivity,by positivity,?_⟩
  intro V dom D hi z mids w
  obtain ⟨le,top⟩ := max_le_iff.mp hi
  have q := large _ top
  obtain ⟨F,G,g,f,c⟩ := get V dom D le q z mids w
  exact ⟨_,c.comparison q ep lp kp.le f w.wide mids⟩

theorem marked_of_interpolation (h : Interpolated) : MarkedCardy :=
  marked_of_corrected h.corrected

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
