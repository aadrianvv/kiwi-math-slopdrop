import KiwiLean.R404.PivotalComparison
import KiwiLean.R398.PeelScenePower

/-! # A third scan on the shrinking angular window

The two Cardy tests have fixed separation. The pivotal quadrilateral
can have much smaller gaps. All its marks still survive when their
distance to the current tip exceeds twice the one-tile angular step. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

variable {V W : Set Site} {p x y : Site} {D : Pointed V} {E : Pointed W}
    {G : Gap D p} {u δ : ℝ}

theorem auxiliary (Z : Zoom D E p u δ) {a b : ℝ} (sep : 2*u ≤ distEnd a)
    (range : b ∈ Icc 0 (2*π)) (same : E.edge b = D.edge a) :
    Z.transition.Forward a (b+D.step E) := by
  have phys := (D.join E b).trans same
  obtain ⟨l,r⟩ := le_min_iff.mp sep
  obtain ⟨sl,sr⟩ := abs_le.mp Z.signed
  have branch : |b+D.step E-a| ≤ 2*π-u := by
    rw [abs_le]
    constructor <;> linarith only [range.1,range.2,l,r,sl,sr,Z.pos]
  have near := Z.retained phys branch
  have lo := (abs_le.mp near).1
  refine ⟨by linarith only [near,Z.pos],by linarith only [lo,l,Z.pos],?_,?_⟩
  · rw [Z.value]
    exact D.disk_value E phys
  apply Z.outside
  rw [phys]
  intro hit
  have cmp := Z.diameter p Z.member _ hit _ Z.start
  rw [← D.relative_dist,← D.edge_zero,D.relative_edge,D.relative_edge] at cmp
  have h := no_wrap (a := 0) (b := a) Z.pos
    (by rw [abs_le];constructor <;> linarith only [l,r,Z.pos,two_le_pi])
    (by linarith only [cmp,Z.tiny.le,Z.pos])
  linarith only [(abs_le.mp h).2,l,Z.pos]

variable {a : Triple} (S : Splice G)

def intact (a : Triple) := ∀ i, 2*S.r < distEnd (a i)

theorem inside (ok : intact S a) (i : Fin 3) : a i ∈ Ioo S.u S.v := by
  obtain ⟨l,r⟩ := lt_min_iff.mp (ok i)
  constructor <;> linarith only [l,r,S.old_left,S.old_right]

theorem tags (c : Bool) (tag : Tagged D a)
    (ok : intact S a) : Tagged (G.next c) (S.move_marks c a) := by
  have keep := inside S ok
  refine ⟨fun i => S.carry_range c (keep i),fun i => ?_,
    S.carry_mono c (keep 0) (keep 1) tag.first,S.carry_mono c (keep 1) (keep 2) tag.next⟩
  rw [Splice.move_marks,S.carry_same c (keep i)]
  exact tag.corner i

theorem reveal (c : Bool) (dom : Domain (keep V p))
    (ok : intact S a) (e : Exposed V p y) (near : D.offset (middle p y) ≤ 2*S.r) :
    Reveal (D.quad G.dom a) ((G.next c).quad dom (S.move_marks c a)) p c := by
  have survives := inside S ok
  have new_lt {x : Site} (e : Exposed (keep V p) x p) (i : Fin 3) :
      (G.next c).offset (middle x p) < S.carry c (a i) ↔ c = true := by
    have eq := S.new_before c e (survives i).1
    rwa [Splice.width,Splice.last,ite_eq_left (survives i).2] at eq
  have old_lt {x b : Site} (e : Exposed V x b) (hx : x ∈ keep V p) (i : Fin 3) :
      (G.next c).offset (middle x b) < S.carry c (a i) ↔ D.offset (middle x b) < a i := by
    obtain ⟨mem,same⟩ := S.mid_carry e hx c
    rw [same,S.carry_mono c |>.lt_iff_lt mem (survives i)]
  have old_gt {x b : Site} (e : Exposed V x b) (hx : x ∈ keep V p) (i : Fin 3) :
      S.carry c (a i) < (G.next c).offset (middle x b) ↔ a i < D.offset (middle x b) := by
    obtain ⟨mem,same⟩ := S.mid_carry e hx c
    rw [same,S.carry_mono c |>.lt_iff_lt (survives i) mem]
  refine ⟨G.member,⟨y,e,near.trans_lt (lt_min_iff.mp (ok 0)).1⟩,rfl,?_,?_,?_⟩
  · rintro x ⟨⟨b,hb,after,before⟩,_⟩
    exact S.survives hb ⟨(survives 1).1.trans after,before.trans (survives 2).2⟩
  · intro x hx
    constructor
    · rintro ⟨b,hb,after,before⟩
      rcases hb.split with old|eq
      · exact ⟨b,old,(old_gt old hx 1).mp after,(old_lt old hx 2).mp before⟩
      subst b
      exact False.elim (after.not_ge ((new_lt hb 1).mpr ((new_lt hb 2).mp before)).le)
    rintro ⟨b,hb,after,before⟩
    exact ⟨b,hb.persists hx,(old_gt hb hx 1).mpr after,(old_lt hb hx 2).mpr before⟩
  intro x hx
  constructor
  · rintro ⟨b,hb,before⟩
    rcases hb.split with old|eq
    · exact Or.inl ⟨b,old,(old_lt old hx 0).mp before⟩
    subst b
    exact Or.inr ⟨(new_lt hb 0).mp before,adjacent_symm hb.adj⟩
  rintro (⟨b,hb,before⟩|⟨eq,adj⟩)
  · exact ⟨b,hb.persists hx,(old_lt hb hx 0).mpr before⟩
  have hit : Exposed (keep V p) x p :=
    ⟨hx,fun inK => (keep_mem inK).2 rfl,adjacent_symm adj⟩
  exact ⟨p,hit,(new_lt hit 0).mpr eq⟩

#print axioms auxiliary
#print axioms tags
#print axioms reveal
end KiwiLean.R404.Triangular.PivotalAngle
