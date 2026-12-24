import KiwiLean.R404.PivotalUniform

/-! # The angular barrier at a collision

Each of the six pairwise gaps dominates the cube of the angular
mass. Consequently, a positive lower barrier automatically certifies
all the angular separations needed for comparison or for pinning. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem marked_gaps {Q : Quad} (marked : MarkedQuad Q) :
    (∀ i, Q.offsets i ∈ Ioo (0:ℝ) (2*π)) ∧
    Q.offsets 1-Q.offsets 0 ∈ Ioo (0:ℝ) (2*π) ∧
    Q.offsets 2-Q.offsets 1 ∈ Ioo (0:ℝ) (2*π) ∧
    Q.offsets 2-Q.offsets 0 ∈ Ioo (0:ℝ) (2*π) := by
  obtain ⟨_,_,_,z,_,tag,rfl⟩ := marked
  have cmp (i j : Fin 3) (lt : z i < z j) : z j - z i ∈ Ioo (0:ℝ) (2*π) :=
    ⟨sub_pos.mpr lt,sub_lt_self _ (tag.range i).1 |>.trans (tag.range j).2⟩
  exact ⟨tag.range,cmp 0 1 tag.first,cmp 1 2 tag.next,cmp 0 2 (tag.first.trans tag.next)⟩

theorem marked_apart {Q : Quad} (marked : MarkedQuad Q) : Apart Q.offsets := by
  obtain ⟨a,b,c,d⟩ := marked_gaps marked
  have good {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) : 0 < chord x :=
    KiwiLean.R398.Arm.Transform.Radial.sine_pos h
  exact ⟨good (a _),good (a _),good (a _),good b,good c,good d⟩

theorem chord_gap {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) : chord x ≤ distEnd x := by
  have le (t : ℝ) (pos : 0 < t) : chord t ≤ t :=
    (sin_le (by positivity : 0 ≤ t/2)).trans (by linarith)
  refine le_min (le _ h.1) ?_
  rw [← chord_turn]
  exact le _ (sub_pos.mpr h.2)

theorem mass_wide {Q : Quad} (marked : MarkedQuad Q) {L : ℝ}
    (le : 1/L ≤ mass 1 Q.offsets ^ 3) : Wide L Q.offsets := by
  obtain ⟨a,b,c,d⟩ := marked_gaps marked
  have bound {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (2*π))
      (s : 3*logMass Q.offsets ≤ logChord x) : 1/L ≤ distEnd x := by
    refine le.trans (le_trans ?_ (chord_gap hx))
    have p : 0 < chord x := KiwiLean.R398.Arm.Transform.Radial.sine_pos hx
    apply (log_le_log_iff (pow_pos (mass_pos 1 Q.offsets) 3 : 0 < mass 1 Q.offsets ^ 3) p).mp
    rw [log_pow,mass,log_exp,one_mul,Nat.cast_ofNat]
    exact s
  have h := marked_apart marked
  have up {x : ℝ} (xp : 0 < chord x) : logChord x ≤ 0 := log_nonpos xp.le (sin_le_one _)
  have gaps : 3*logMass Q.offsets ≤ logChord (Q.offsets 0) ∧
      3*logMass Q.offsets ≤ logChord (Q.offsets 1) ∧
      3*logMass Q.offsets ≤ logChord (Q.offsets 2) ∧
      3*logMass Q.offsets ≤ logChord (Q.offsets 1-Q.offsets 0) ∧
      3*logMass Q.offsets ≤ logChord (Q.offsets 2-Q.offsets 1) ∧
      3*logMass Q.offsets ≤ logChord (Q.offsets 2-Q.offsets 0) := by
    unfold logMass
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [up h.left,up h.middle,up h.right,up h.first,up h.last,up h.outer]
  obtain ⟨i,j,k,l,m,n⟩ := gaps
  refine ⟨?_,bound b l,bound c m,bound d n⟩
  intro u
  apply bound (a u)
  fin_cases u
  · exact i
  · exact j
  · exact k

theorem positive_wide {Q : Quad} (marked : MarkedQuad Q) {δ L : ℝ}
    (small : decay δ Q * factor δ ≤ 1) (pos : 0 < barrier δ (-1) Q)
    (tiny : 1/L ≤ (decay δ Q/2)^3) : Wide L Q.offsets := by
  have dp : 0 < decay δ Q := exp_pos _
  have g : decay δ Q/2 ≤ mass 1 Q.offsets := by
    by_contra! h
    have le := lower_collision dp.le small (z := Q.offsets) (by linarith only [h])
    rw [barrier,testWeight,neg_one_mul,neg_mul,← sub_eq_add_neg] at pos
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le le)
  exact mass_wide marked (tiny.trans (pow_le_pow_left₀ (by positivity) g _))

#print axioms positive_wide
end KiwiLean.R404.Triangular.PivotalAngle
