import KiwiLean.R404.TriangularEuclideanShortcut
import KiwiLean.R404.TriangularShortcutAnnularTests
/-! Unordered polychromatic six arms, with *no alternating-order hypothesis*.
Camia–Newman (2007), Lemma 6.1 and (11), use six disjoint monochromatic
crossings of a round annulus, not all of the same colour. An arm below has
a same-colour entering edge, an entirely internal nearest-neighbour walk,
and a same-colour leaving edge. All six witness supports, edges included,
are disjoint. Clipping is entirely deterministic and uses real Euclidean
radii and the actual scaled triangular lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
abbrev Six := Fin 4 ⊕ Fin 2

def CrossBand (d:Site→ℝ) (u v:ℝ) (V:Set Site) : Prop :=
  ∃ a x y b : Site, a∈V ∧ b∈V ∧ d a≤u ∧ v≤d b ∧ adjacent a x ∧ adjacent y b ∧
    Walk (V ∩ {z | u<d z ∧ d z<v}) x y

theorem clip {d:Site→ℝ}{u v e:ℝ} (step:∀ x y,adjacent x y→d y≤d x+e)
    (room:u+e<v) {V:Set Site}{start finish:Site} (w:Walk V start finish)
    (small:d start≤u) (large:v≤d finish) (ep:0≤e) : CrossBand d u v V := by
  have inside:d start<v:=by linarith only [small,room,ep]
  rcases w.stay_or_first_exit (D:={z|d z<v}) inside with stay|⟨y,b,pre,yb,bW,bout⟩
  · exact (not_lt_of_ge large (Walk.target_mem stay).2).elim
  have bv:v≤d b:=le_of_not_gt bout
  have uy:u<d y:=by linarith only [bv,step y b yb,room]
  rcases pre.symm.stay_or_first_exit (D:={z|u<d z}) uy with stay|⟨x,a,arm,xa,am,ao⟩
  · exact (not_lt_of_ge small (Walk.target_mem stay).2).elim
  have bounded : Walk (V ∩ {z|u<d z ∧ d z<v}) x y := by
    apply arm.symm.mono
    rintro z ⟨⟨c,hi⟩,lo⟩
    exact ⟨c,lo,hi⟩
  exact ⟨a,x,y,b,am.1,bW,le_of_not_gt ao,bv,adjacent_symm xa,yb,bounded⟩

def mixedRound (R:ℝ) (z:PhysicalPlane) (u v:ℝ) : Set Config :=
  {ω| ∃ (colors:Six→Bool) (V:Six→Set Site),
    (∃ i,colors i=true) ∧ (∃ i,colors i=false) ∧ Pairwise (Disjoint on V) ∧
    (∀ i x,x∈V i→ω x=colors i) ∧
    ∀ i,CrossBand (fun x=>dist (scaledEquilateral R x) z) u v (V i)}

theorem inside_mixed {R u v:ℝ} (rp:0<R) {c:Site}{r t:ℕ} (a:2*(r:ℝ)≤R*u)
    (b:2*(R*v)≤(t:ℝ)) (room:u+R⁻¹<v) :
    {ω|AnnularShortcutSixArms ω c r t} ⊆ mixedRound R (scaledEquilateral R c) u v := by
  rintro ω ⟨W⟩
  let colors : Six → Bool := Sum.elim (fun _=>true) (fun _=>false)
  refine ⟨colors,W.region,⟨Sum.inl 0,rfl⟩,⟨Sum.inr 0,rfl⟩,W.disjoint,?_,?_⟩
  · rintro (i|i) x mem <;> exact (W.colored _ mem).1.1
  · intro i
    apply clip (fun _ _ h=>adjacent_dist_scaledEquilateral_le rp _ h) room (W.walk i) _ _ (inv_nonneg.mpr rp.le)
    · apply (mul_le_mul_iff_right₀ rp).mp
      rw [dist_comm]
      have bound: latticeDist c (W.source i)≤r:=W.starts i
      exact ((scaledEquilateral_latticeDist_comparison rp c _).2.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by norm_num))).trans a
    · apply (mul_le_mul_iff_right₀ rp).mp
      rw [dist_comm]
      have H: (t:ℝ)≤2*(R*dist (scaledEquilateral R c) (scaledEquilateral R (W.target i))) := by
        simpa only [W.ends i] using (scaledEquilateral_latticeDist_comparison rp c (W.target i)).1
      linarith only [H,b]

#print axioms inside_mixed
end KiwiLean.R404.Triangular.OrdinaryArms
