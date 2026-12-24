import KiwiLean.R398.PeelFirstSide

/-!
# Exact status of every boundary-edge midpoint

An old exposed edge at a kept site survives verbatim. Conversely,
if an old midpoint is on the interior of the surviving arc then its
inside site is kept. The remaining new midpoints are precisely those
on sides facing the removed tile.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Exposed (V : Set Site) (x y : Site) : Prop where
  inside : x ∈ V
  outside : y ∉ V
  adj : adjacent x y

namespace Exposed

variable {V : Set Site} {p x y : Site}

theorem mem (e : Exposed V x y) : middle x y ∈ frontier (tileRegion V) :=
  edge_frontier e.inside e.outside e.adj

theorem persists (e : Exposed V x y) (hx : x ∈ keep V p) : Exposed (keep V p) x y :=
  ⟨hx,fun h => e.outside (kept_sub h),e.adj⟩

theorem split (e : Exposed (keep V p) x y) : Exposed V x y ∨ y = p := by
  rcases eq_or_ne y p with eq|ne
  · exact Or.inr eq
  · exact Or.inl ⟨kept_sub e.inside,
      fun h => e.outside (keep_adjacent e.inside e.adj h ne),e.adj⟩

theorem kept (e : Exposed V x y) (mem : middle x y ∈ frontier (tileRegion (keep V p))) :
    x ∈ keep V p := by
  rw [frontier_tiles] at mem
  obtain ⟨q,hq,hit⟩ := mem_union.mp mem.1
  rcases middle_only e.adj hit with eq|eq
  · exact eq ▸ hq
  · exact False.elim (e.outside (eq ▸ kept_sub hq))

theorem off (e : Exposed V x y) (hp : p ∈ V) (hx : x ∈ keep V p) :
    middle x y ∉ tile p := by
  intro hit
  rcases middle_only e.adj hit with eq|eq
  · exact (keep_mem hx).2 eq.symm
  · exact e.outside (eq ▸ hp)

end Exposed

namespace Gap

variable {V : Set Site} {p x y : Site} {D : Pointed V} (G : Gap D p)

theorem locate {z : ℂ} (hz : z ∈ frontier (tileRegion (keep V p))) (off : z ∉ tile p) :
    ∃ t ∈ Ioo G.a G.b, G.E.edge t = z := by
  let t := toIcoMod two_pi_pos G.a (G.E.offset z)
  have interval := toIcoMod_mem_Ico two_pi_pos G.a (G.E.offset z)
  have same : G.E.edge t = z := by
    unfold t toIcoMod
    rw [G.E.edge_periodic.sub_zsmul_eq,G.E.edge_offset hz]
  exact ⟨t,(G.kept t (Ico_subset_Icc_self interval)).mp (same.symm ▸ off),same⟩

theorem old_mid (e : Exposed V x y) (hx : x ∈ keep V p) :
    ∃ t ∈ Ioo G.a G.b, G.pos t = D.offset (middle x y) ∧
      ∀ c, (G.next c).offset (middle x y) = t-G.shift c := by
  obtain ⟨t,ht,same⟩ := G.locate (e.persists hx).mem (e.off G.member hx)
  rw [← same]
  exact ⟨t,ht,rfl,fun c => G.new_offset c ht⟩

theorem tile_mid (e : Exposed (keep V p) x p) (c : Bool) :
    (c = true → (G.next c).offset (middle x p) ≤ G.a-G.shift c) ∧
    (c = false → G.b-G.shift c ≤ (G.next c).offset (middle x p)) := by
  let t := (G.next c).offset (middle x p)
  have pos : 0 < t := (G.next c).offset_pos _
  have top : t < 2*π := (G.next c).offset_lt e.mem ((G.corner c).not_middle e.adj).symm
  have off : t+G.shift c ∉ Ioo G.a G.b := by
    intro ht
    apply G.free ht
    have same := G.new_edge c (t+G.shift c)
    rw [add_sub_cancel_right,show t = (G.next c).offset (middle x p) from rfl,
      (G.next c).edge_offset e.mem] at same
    rw [← same,middle_swap]
    exact middle_tile (adjacent_symm e.adj)
  change (c = true → t ≤ _) ∧ (c = false → _ ≤ t)
  constructor
  · intro eq
    have shift : G.shift c = G.b - 2*π := by rw [eq];rfl
    exact le_of_not_gt fun lt => off ⟨by linarith only [lt],by linarith only [shift,top]⟩
  · intro eq
    have shift : G.shift c = G.a := by rw [eq];rfl
    exact le_of_not_gt fun lt => off ⟨by linarith only [shift,pos],by linarith only [lt]⟩

end Gap

namespace Splice

variable {V : Set Site} {p x y : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

theorem survives (e : Exposed V x y) (range : D.offset (middle x y) ∈ Ioo S.u S.v) :
    x ∈ keep V p := by
  apply e.kept
  have b := G.E.edge_mem (S.pull (D.offset (middle x y)))
  rwa [S.coincide range,D.edge_offset e.mem] at b

theorem mid_carry (e : Exposed V x y) (hx : x ∈ keep V p) (c : Bool) :
    D.offset (middle x y) ∈ Ioo S.u S.v ∧
      (G.next c).offset (middle x y) = S.carry c (D.offset (middle x y)) := by
  obtain ⟨t,ht,eq,read⟩ := G.old_mid e hx
  have range := S.limits ht
  rw [eq] at range
  have same := G.injective (S.inside range) ht ((S.back range).trans eq.symm)
  exact ⟨range,by rw [read,carry,same]⟩

theorem new_before (c : Bool) (e : Exposed (keep V p) x p) {L : ℝ} (wide : S.u < L) :
    (G.next c).offset (middle x p) < S.width c L ↔ c = true := by
  obtain ⟨white,black⟩ := G.tile_mid e c
  rw [width]
  constructor
  · intro before
    by_contra! h
    have eq : c = false := Bool.eq_false_iff.mpr h
    linarith only [before,black eq,(S.last_mem wide).2]
  · intro eq
    linarith only [white eq,(S.last_mem wide).1]

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
