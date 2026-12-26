import KiwiLean.R404.RingRoughRailPattern

/-! A diagonal pinch cannot carry a path between separated terminals
except on a vanishing one-arm event. The estimate is independent
of the moving pivot and of the other observations in the field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def crossPiece (w : Seam.Window) (c : ℕ → Site) (t : Quadrant → Bool)
    (p q : Tile) (b : Bool) : Signal := fun n =>
  {u | across (piece w c t n ∩ openSites (sameColour b u)) (p n).sites (q n).sites}

def singleSide (v : Quadrant) : Quadrant → Bool := fun u => decide (u = v)

variable {p q : Tile} {t : Quadrant → Bool}

theorem Remote.apart (far : Remote p q) (H : ℕ) :
    ∀ᶠ n in atTop, ∀ c : Site, ∀ x ∈ (p n).sites, ∀ y ∈ (q n).sites,
      x ∉ boxAround c H ∨ y ∉ boxAround c H := by
  obtain ⟨r,rp,h⟩ := far
  filter_upwards [h,(mesh_big.const_mul_atTop rp).eventually
    (eventually_gt_atTop ((H+H:ℕ):ℝ))] with n gap big c x hx y hy
  by_contra! both
  have sm := (latticeDist_triangle x c y).trans
    (Nat.add_le_add (show latticeDist x c ≤ H by rw [latticeDist_comm];exact both.1)
      (show latticeDist c y ≤ H from both.2))
  exact big.not_ge ((gap x hx y hy).trans (by exact_mod_cast sm))

theorem small_corner {ε : ℝ} (ep : 0 < ε) :
    ∃ H, ∀ c : Site, (siteLaw critical).real (BoxArm c 20 H ∪ BoxArmBlack c 20 H) ≤ ε := by
  obtain ⟨k,_,white⟩ := critical_boxArm_small _ (half_pos ep)
  obtain ⟨l,_,black⟩ := critical_boxArmBlack_small _ (half_pos ep)
  refine ⟨max k l*20,fun c => ?_⟩
  apply (measureReal_union_le ..).trans
  exact (add_le_add (white c 20 _ le_rfl (Nat.mul_le_mul_right _ (le_max_left ..)))
    (black c 20 _ le_rfl (Nat.mul_le_mul_right _ (le_max_right ..)))).trans (le_of_eq (add_halves ε))

theorem diagonal_exact (diag : diagonal t) (w : Seam.Window) (c : ℕ → Site)
    (b : Bool) (n H : ℕ)
    (apart : ∀ x ∈ (p n).sites, ∀ y ∈ (q n).sites, x ∉ boxAround (c n) H ∨ y ∉ boxAround (c n) H)
    (u : Config) (clear : u ∉ BoxArm (c n) 20 H ∪ BoxArmBlack (c n) 20 H) :
    u ∈ crossPiece w c t p q b n ↔
      ∃ v, t v = true ∧ u ∈ crossPiece w c (singleSide v) p q b n := by
  have safe : ¬ across (openSites (sameColour b u)) (boxAround (c n) 1) (boxAround (c n) H)ᶜ := by
    rintro ⟨x,hx,y,hy,walk⟩
    have low : x ∈ boxAround (c n) 20 := (show latticeDist _ _ ≤ 1 from hx).trans (by decide)
    apply clear
    cases b
    · exact .inr ⟨x,low,y,hy,walk⟩
    exact .inl ⟨x,low,y,hy,walk⟩
  have rule := diagonal_leaf_read (D:=piece w c t n) diag (fun _ hz => hz.2) H apart safe
  refine rule.trans (exists_congr fun v => and_congr_right fun hv => ?_)
  have eq : piece w c t n ∩ Seam.sector (c n) v = piece w c (singleSide v) n := by
    ext z
    simp only [piece,singleSide,Seam.sector,Set.mem_inter_iff,
      Set.mem_ofPred_eq,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2,hv]⟩,h.2⟩⟩
  rw [eq]
  rfl

#print axioms diagonal_exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
