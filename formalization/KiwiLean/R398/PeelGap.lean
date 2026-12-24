import KiwiLean.R398.PeelBoundaryArc

/-!
# The angular map on the part left untouched

Take the old tip as angular origin in both disk charts. Off the removed
tile the new boundary is literally part of the old one; hence the
offset map is continuous and injective throughout the retained interval.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def DomainCharts : Prop := ∀ V, Domain V → Nonempty (DiskMap V)

structure Gap {V : Set Site} (D : Pointed V) (p : Site) where
  dom : Domain V
  member : p ∈ V
  start : D.edge 0 ∈ tile p
  E : Pointed (keep V p)
  axis : E.d = D.d
  a : ℝ
  b : ℝ
  low : 0 ≤ a
  high : a < 2*π
  ab : a < b
  short : b < a+2*π
  kept : ∀ t ∈ Icc a (a+2*π), E.edge t ∉ tile p ↔ t ∈ Ioo a b

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p)

theorem exists_gap (charts : DomainCharts) (D : Pointed V) (dom : Domain V)
    (member : p ∈ V) (start : D.edge 0 ∈ tile p)
    (ne : (0:Site) ≠ p) (boundary : ∃ y ∉ V, adjacent p y) : Nonempty (Gap D p) := by
  obtain ⟨W⟩ := charts _ (kept_domain dom member ne boundary)
  obtain ⟨J⟩ := charts _ (rejoin_domain dom member ne)
  let E : Pointed (keep V p) := ⟨W,D.d,D.unit⟩
  obtain ⟨a,b,l,h,ab,short,k⟩ := retained_interval dom member ne boundary E J
  exact ⟨⟨dom,member,start,E,rfl,a,b,l,h,ab,short,k⟩⟩

theorem on_left : G.E.edge G.a ∈ tile p := by
  by_contra off
  exact lt_irrefl _ (((G.kept G.a ⟨le_rfl,le_add_of_nonneg_right two_pi_pos.le⟩).mp off).1)

theorem on_right : G.E.edge G.b ∈ tile p := by
  by_contra off
  exact lt_irrefl _ (((G.kept G.b ⟨G.ab.le,G.short.le⟩).mp off).2)

theorem free {t : ℝ} (mem : t ∈ Ioo G.a G.b) : G.E.edge t ∉ tile p :=
  (G.kept t ⟨mem.1.le,mem.2.le.trans G.short.le⟩).mpr mem

include G in
theorem original {z : ℂ} (hz : z ∈ frontier (tileRegion (keep V p))) (off : z ∉ tile p) :
    z ∈ frontier (tileRegion V) := by
  rw [(show IsOpen (tileRegion (keep V p)) from isOpen_interior).frontier_eq] at hz
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq]
  exact ⟨closure_mono (tileRegion_mono kept_sub) hz.1,
    fun old => off (replacement_tile G.dom.1 old hz.1 hz.2)⟩

def pos (t : ℝ) := D.offset (G.E.edge t)

theorem agree {t : ℝ} (ht : t ∈ Ioo G.a G.b) : D.edge (G.pos t) = G.E.edge t :=
  D.edge_offset (G.original (G.E.edge_mem t) (G.free ht))

theorem bounds {t : ℝ} (ht : t ∈ Ioo G.a G.b) : G.pos t ∈ Ioo 0 (2*π) :=
  ⟨D.offset_pos _,D.offset_lt (G.original (G.E.edge_mem t) (G.free ht))
    (fun eq => G.free ht (eq.symm ▸ G.start))⟩

theorem cont : ContinuousOn G.pos (Ioo G.a G.b) := by
  have sub : G.E.edge '' Ioo G.a G.b ⊆ frontier (tileRegion V) := by
    rintro z ⟨t,ht,rfl⟩
    exact G.original (G.E.edge_mem t) (G.free ht)
  have cut : D.edge 0 ∉ G.E.edge '' Ioo G.a G.b := by
    rintro ⟨t,ht,eq⟩
    exact G.free ht (eq.symm ▸ G.start)
  exact (D.offset_cont sub cut).comp G.E.edge_cont.continuousOn (mapsTo_image _ _)

theorem injective : InjOn G.pos (Ioo G.a G.b) := by
  intro t ht u hu eq
  apply G.E.edge_inj G.short (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu)
  rw [← G.agree ht,← G.agree hu,eq]

theorem value (t : ℝ) : D.change G.E (direction t) = D.relative (G.E.edge t) := by
  rw [Pointed.change,Pointed.edge,G.axis]

theorem direction_eq {t : ℝ} (ht : t ∈ Ioo G.a G.b) :
    D.change G.E (direction t) = direction (G.pos t) := by
  rw [G.value,← G.agree ht,D.relative_edge]

def move {r h : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) : Move r where
  F := D.change G.E
  regular := D.smooth G.E kept_sub
  zero := D.change_zero G.E
  boundary := D.change_boundary G.E kept_sub
  defect := by
    rw [D.change_deriv,Complex.ofReal_re,sub_le_comm,le_div_iff₀ D.toDiskMap.pos]
    exact D.toDiskMap.retain G.dom.1 G.dom.2.1 G.member mesh rp
      (by linarith only [sm.le,sm.tiny]) D.unit (D.edge_zero ▸ G.start)

theorem on_tile {r : ℝ} (mesh : D.Mesh r) {t : ℝ} (hit : G.E.edge t ∈ tile p) :
    dist (D.change G.E (direction t)) 1 ≤ r := by
  rw [G.value,← at_zero,← D.relative_edge 0,D.relative_dist]
  exact mesh p G.member _ hit _ G.start

end Gap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
