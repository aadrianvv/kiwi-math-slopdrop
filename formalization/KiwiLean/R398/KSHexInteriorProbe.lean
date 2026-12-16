import KiwiLean.R398.KSHexShadow
import KiwiLean.R398.CardyFiniteData

/-!
# An interior probe with a deterministic ordinary box witness

Lift the whole small closed disk, with no regularity assumption on
the ambient boundary. Every site touching the probe lies in the
inner box. Even the four-step enlargement of the outer box is in the
domain, providing separation from all boundary marks at once.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

def Touches {V : Set Site} (v : Vertex V) (x : Site) : Prop :=
  ∃ e : Edge V, (graph V).Incident v e ∧ ∃ b : Bool, x = face e.val.1 b

variable {V S : Set Site} {p q : Site} {m n : Mid}

theorem Touches.rim_neighbor {v : Vertex V} (t : Touches v p) (inside : v ∈ rim V S) :
    ∃ x ∈ S, x = p ∨ adjacent x p := by
  obtain ⟨e,inc,b,rfl⟩ := t
  exact rim_near inside inc b

theorem Touches.physical {v : Vertex V} (t : Touches v p) {w : ℂ} {l : ℝ}
    (inside : v ∈ rim V (shadow V (closedBall w l))) : dist (center p) w ≤ l+2 := by
  obtain ⟨x,⟨_,u,hu,hit⟩,e⟩ := t.rim_neighbor inside
  have step : dist (center p) (center x) ≤ 1 := by
    rcases e with rfl|e
    · simp
    rw [unit_distance (adjacent_symm e)]
  have tile := tile_bound hit
  rw [dist_comm] at tile
  linarith only [step,tile,mem_closedBall.mp hu,dist_triangle4 (center p) (center x) u w]

theorem box_scales {l d : ℝ} (lp : 2 ≤ l) (wide : 4096*l ≤ d) :
    ∃ a b : ℕ, 20 ≤ a ∧ a ≤ b ∧ (a:ℝ)/(b:ℝ) ≤ 4096*(l/d) ∧
      2*(l+3) ≤ (a:ℝ) ∧ 2*(b:ℝ)+9 < d := by
  let a := ⌈10*l⌉₊
  let b := ⌊d/8⌋₊
  have dp : 0 < d := by linarith only [lp,wide]
  have low : 10*l ≤ (a:ℝ) := Nat.le_ceil _
  have top : (a:ℝ) < 10*l+1 := Nat.ceil_lt_add_one (by linarith only [lp])
  have out : (b:ℝ) ≤ d/8 := Nat.floor_le (by positivity)
  have cut : d/8 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have bp : 0 < (b:ℝ) := by linarith only [cut,lp,wide]
  refine ⟨a,b,?_,?_,?_,by linarith only [lp,low],by linarith only [lp,wide,out]⟩
  · exact_mod_cast (show (20:ℝ) ≤ a by linarith only [lp,low])
  · exact_mod_cast (show (a:ℝ) ≤ b by linarith only [lp,top,cut,wide])
  rw [← mul_div_assoc,div_le_div_iff₀ bp dp]
  exact mul_le_mul (by linarith only [lp,top] : (a:ℝ) ≤ 16*l)
    (by linarith only [cut,lp,wide] : d ≤ 256*b) dp.le (by linarith only [lp]) |>.trans_eq (by ring)

theorem interior_probe (hm : Active V m) (hn : Active V n)
    {w : ℂ} {l d : ℝ} (lp : 2 ≤ l) (wide : 4096*l ≤ d) (room : ball w d ⊆ tileRegion V)
    (left : dist (point m) w ≤ l) (right : dist (point n) w ≤ l) :
    ∃ (P : Probe (graph V) (middleVertex hm) (middleVertex hn)) (c : Site) (a b : ℕ),
      20 ≤ a ∧ a ≤ b ∧ (a:ℝ)/(b:ℝ) ≤ 4096*(l/d) ∧
      (∀ v ∈ P.sites, ∀ x, Touches v x → x ∈ boxAround c a) ∧
      boxAround c (b+4) ⊆ V := by
  have sub : closedBall w l ⊆ closure (tileRegion V) :=
    (closedBall_subset_ball (by linarith only [lp,wide])).trans (room.trans subset_closure)
  obtain ⟨P,pr⟩ := shadow_probe hm hn sub (convex_closedBall w l).isPreconnected left right
  obtain ⟨c,hc⟩ := tile_near w
  have close := tile_bound hc
  obtain ⟨a,b,ha,ab,ratio,inner,outer⟩ := box_scales lp wide
  refine ⟨P,c,a,b,ha,ab,ratio,?_,?_⟩
  · intro v hv x touch
    apply Crosscut.to_box
    linarith only [dist_triangle (center x) w (center c),close,touch.physical (pr hv),inner]
  intro y hy
  by_contra off
  apply tile_outside off (center_tile y)
  apply room
  rw [mem_ball]
  rw [dist_comm] at close
  have cmp := Crosscut.from_box hy
  push_cast at cmp
  linarith only [dist_triangle (center y) (center c) w,close,cmp,outer]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
