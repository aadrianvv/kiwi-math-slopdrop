import KiwiLean.R398.CardyWindow

/-!
# From a corrected midpoint observable to the marked Cardy theorem

The midpoint input is formulated only for actual exposed edges of
the finite triangular-lattice domain. Its crossing convention uses
the incident tile of each marked half-edge. The vertex conclusion
is the exact one used by the peeling dynamics.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def MidpointEstimate : Prop :=
  ∃ A β L : ℝ, 0 < A ∧ 0 < β ∧
    ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), L ≤ radius V →
      ∀ z : Triple, MidMarks D z → Window z →
        |(midQuad D dom z).prob - Phi z| ≤ localError A β V

def Corrected : Prop :=
  ∃ α ξ γ C B L : ℝ, 0 < γ ∧ γ < α ∧ 0 < ξ ∧ 0 < C ∧ 0 ≤ B ∧
    ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), L ≤ radius V →
      ∀ z : Triple, MidMarks D z → Window z →
        ∃ H, Comparison z H (midQuad D dom z).prob B
          (C * radius V ^ (-α)) (C * radius V ^ (-ξ)) (radius V ^ (-γ))

theorem Corrected.midpoints (h : Corrected) : MidpointEstimate := by
  obtain ⟨α,ξ,γ,C,B,L,gp,slack,xp,cp,bp,test⟩ := h
  obtain ⟨K,β,kp,pos,estimate⟩ := comparison_power gp slack xp cp bp
  refine ⟨K,β,max L 1,kp,pos,?_⟩
  intro V dom D large z mid w
  obtain ⟨le,one⟩ := max_le_iff.mp large
  obtain ⟨H,cmp⟩ := test V dom D le z mid w
  exact estimate z H _ _ w.wide one cmp

theorem finite_transfer {V : Set Site} (dom : Domain V) {D : Pointed V}
    {K r e : ℝ} (k : WindowBound K) (mesh : D.Mesh r) (pos : 0 < r) (small : 10*r ≤ 1/8)
    (bound : ∀ (E : Pointed V) (a : Triple), MidMarks E a → Window a →
      |(midQuad E dom a).prob - Phi a| ≤ e)
    {z : Triple} (w : Test z) :
    |(D.quad dom z).prob - Phi z| ≤ e + K*(10*r) := by
  have cmp (q : Shifted D z r) :
      |(midQuad (D.repoint q.a) dom q.offsets).prob - Phi z| ≤ e + K*(10*r) := by
    obtain ⟨win,move⟩ := k.move w ((q.near pos).trans small)
    have close := bound _ _ q.marks win
    exact (abs_sub_le _ (Phi q.offsets) _).trans
      (add_le_add close (move.trans (mul_le_mul_of_nonneg_left (q.near pos) k.pos.le)))
  obtain ⟨⟨q,lower⟩,⟨p,upper⟩⟩ := bracket dom mesh pos w.window.wide
  rw [abs_le]
  constructor
  · linarith only [lower,(abs_le.mp (cmp q)).1]
  · linarith only [upper,(abs_le.mp (cmp p)).2]

theorem MidpointEstimate.marked (h : MidpointEstimate) : MarkedCardy := by
  obtain ⟨A,β,L,ap,bp,test⟩ := h
  obtain ⟨K,k⟩ := window_bound
  have small : ∀ᶠ m : ℝ in atTop, 10 * (tileConstant * m ^ (-holder)) ≤ 1/8 := by
    have tend : Tendsto (fun m : ℝ => 10 * (tileConstant * m ^ (-holder))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_rpow_neg_atTop holder_pos).const_mul
        tileConstant).const_mul 10
    exact tend.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨R,sm⟩ := eventually_atTop.mp small
  have kp := k.pos
  have tp := tileConstant_pos
  refine ⟨A+K*(10*tileConstant),min β holder,max R (max L 1),by positivity,
    lt_min bp holder_pos,?_⟩
  intro V dom D _ large z _ w
  obtain ⟨big,mid⟩ := max_le_iff.mp large
  obtain ⟨le,one⟩ := max_le_iff.mp mid
  have rp : 0 < tileConstant * radius V ^ (-holder) :=
    mul_pos tp (Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _)
  refine (finite_transfer dom k D.toDiskMap.power_mesh rp (sm _ big)
    (fun E => test V dom E le) (z := z) w).trans ?_
  unfold localError
  rw [add_mul,mul_assoc K, mul_assoc 10]
  exact add_le_add (mul_le_mul_of_nonneg_left (power_compare one (min_le_left _ _)) ap.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (power_compare one (min_le_right _ _)) tp.le) (by norm_num)) kp.le)

theorem marked_of_corrected (h : Corrected) : MarkedCardy := h.midpoints.marked

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
