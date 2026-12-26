import KiwiLean.R404.RingRoughWallOverlap

/-! A terminal that can be isolated from the other by arbitrarily
large box ratios is discarded by a direct critical one-arm bound.
The terminal may be a moving grid corner and may change its radius
with the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {H : Probe} {p q : Tile}

def Tiny (H : Probe) (p q : Tile) : Prop :=
  ∀ K : ℕ, ∀ᶠ n in atTop, ∃ (c : Site) (r : ℕ), 20 ≤ r ∧
    (∀ x ∈ (p n).sites, x ∈ sites H.D n → x ∈ boxAround c r) ∧
    ∀ x ∈ (q n).sites, x ∈ sites H.D n → x ∉ boxAround c (K*r)

theorem Tiny.vanishes (tiny : Tiny H p q) : Vanishes (H.part p q) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨k,_,white⟩ := critical_boxArm_small _ (show 0 < ε/3 by positivity)
  obtain ⟨l,_,black⟩ := critical_boxArmBlack_small _ (show 0 < ε/3 by positivity)
  let K := max k l
  filter_upwards [tiny K] with n ok
  obtain ⟨c,r,rp,lo,hi⟩ := ok
  let B := BoxArm c r (K*r) ∪ BoxArmBlack c r (K*r)
  have sub : H.part p q n ⊆ shiftConfig (H.z n) ⁻¹' B := by
    rintro ω ⟨x,hx,y,hy,w⟩
    have low := lo x hx w.1.1
    have high := hi y hy w.target_mem.1
    cases b : H.b
    · exact .inr ⟨_,low,_,high,w.mono fun _ hz => by
        change (!(shiftConfig (H.z n) ω _)) = true
        rw [hz.2,b];rfl⟩
    exact .inl ⟨_,low,_,high,w.mono fun _ hz => hz.2.trans b⟩
  have ms : MeasurableSet B :=
    (boxArm_measurable ..).union (KiwiLean.R398.measurable_flipColors (boxArm_measurable ..))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  apply (measureReal_mono sub).trans_lt
  rw [(measurePreserving_shiftConfig critical _).measureReal_preimage ms.nullMeasurableSet]
  have cost : (siteLaw critical).real B ≤ ε/3+ε/3 :=
    (measureReal_union_le ..).trans (add_le_add
      (white c r _ rp (Nat.mul_le_mul_right _ (le_max_left ..)))
      (black c r _ rp (Nat.mul_le_mul_right _ (le_max_right ..))))
  exact cost.trans_lt (by linarith)

theorem Probe.reverse (H : Probe) (p q : Tile) : H.part p q = H.part q p := by
  ext n ω
  exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨y,hy,x,hx,w.symm⟩,fun ⟨x,hx,y,hy,w⟩ => ⟨y,hy,x,hx,w.symm⟩⟩

theorem tiny_adjoin {S : Set Signal} (tiny : Tiny H p q ∨ Tiny H q p) :
    Adjoin S (H.vote p q) := by
  apply H.adjoin_vote
  apply Vanishes.adjoin _ (H.measurable p q)
  rcases tiny with h|h
  · exact h.vanishes
  rw [H.reverse]
  exact h.vanishes

#print axioms tiny_adjoin
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
