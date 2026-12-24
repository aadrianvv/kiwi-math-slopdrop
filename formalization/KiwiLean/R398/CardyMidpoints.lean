import KiwiLean.R398.CardyComparisonPower

/-!
# Four actual midpoints and the corresponding crossing

A marked edge is counted at either endpoint of a midpoint arc. We
work with angular lifts before changing the pointed chart, so crossing
the original cut does not create an exception.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site}

def Mid (D : Pointed V) (t : ℝ) : Prop :=
  ∃ x y, Exposed V x y ∧ D.edge t = middle x y

def MidMarks (D : Pointed V) (z : Triple) : Prop := Mid D 0 ∧ ∀ i, Mid D (z i)

def tilesOn (D : Pointed V) (I : Set ℝ) : Set Site :=
  {x | ∃ y, Exposed V x y ∧ ∃ t ∈ I, D.edge t = middle x y}

def midQuad (D : Pointed V) (dom : Domain V) (z : Triple) : Quad where
  sites := V
  domain := dom
  source := tilesOn D (Icc 0 (z 0))
  target := tilesOn D (Icc (z 1) (z 2))
  offsets := z

theorem shift_mid {D : Pointed V} {s t : ℝ} (mid : Mid D (s+t)) :
    Mid (D.repoint s) t := by
  obtain ⟨x,y,e,h⟩ := mid
  exact ⟨x,y,e,(D.repoint_edge s t).trans h⟩

theorem shift_tiles (D : Pointed V) (s u v : ℝ) :
    tilesOn (D.repoint s) (Icc (u-s) (v-s)) = tilesOn D (Icc u v) := by
  apply Subset.antisymm
  · rintro x ⟨y,e,t,⟨a,b⟩,eq⟩
    exact ⟨y,e,s+t,⟨by linarith,by linarith⟩,(D.repoint_edge s t).symm.trans eq⟩
  · rintro x ⟨y,e,t,⟨a,b⟩,eq⟩
    refine ⟨y,e,t-s,⟨by linarith,by linarith⟩,?_⟩
    rw [D.repoint_edge,add_sub_cancel,eq]

theorem tiles_mono (D : Pointed V) {I J : Set ℝ} (le : I ⊆ J) : tilesOn D I ⊆ tilesOn D J := by
  rintro x ⟨y,e,t,ht,eq⟩
  exact ⟨y,e,t,le ht,eq⟩

theorem original_source (D : Pointed V) (dom : Domain V) (z : Triple) (u : z 0 < 2*π) :
    (D.quad dom z).source = tilesOn D (Ioo 0 (z 0)) := by
  apply Subset.antisymm
  · rintro x ⟨y,e,lt⟩
    exact ⟨y,e,D.offset (middle x y),⟨D.offset_pos _,lt⟩,D.edge_offset e.mem⟩
  · rintro x ⟨y,e,t,ht,eq⟩
    refine ⟨y,e,?_⟩
    rw [← eq,D.offset_edge ⟨ht.1,(ht.2.trans u).le⟩]
    exact ht.2

theorem original_target (D : Pointed V) (dom : Domain V) (z : Triple)
    (l : 0 < z 1) (u : z 2 < 2*π) :
    (D.quad dom z).target = tilesOn D (Ioo (z 1) (z 2)) := by
  apply Subset.antisymm
  · rintro x ⟨y,e,lt⟩
    exact ⟨y,e,D.offset (middle x y),lt,D.edge_offset e.mem⟩
  · rintro x ⟨y,e,t,ht,eq⟩
    refine ⟨y,e,?_⟩
    rw [← eq,D.offset_edge ⟨l.trans ht.1,(ht.2.trans u).le⟩]
    exact ht

theorem nearer_mid {D : Pointed V} {r : ℝ} (mesh : D.Mesh r) (u : ℝ) :
    ∃ t, Mid D t ∧ |t-u| ≤ 2*r := by
  have h := D.edge_mem u
  rw [frontier_tiles] at h
  obtain ⟨x,hx,ax⟩ := mem_union.mp h.1
  obtain ⟨y,hy,ay⟩ := mem_union.mp h.2
  have e : Exposed V x y :=
    ⟨hx,hy,(touching ax ay).resolve_left (fun eq => hy (eq ▸ hx))⟩
  have cmp := mesh x hx _ (middle_tile e.adj) _ ax
  let v := D.offset (middle x y)
  have read : D.edge v = middle x y := D.edge_offset e.mem
  rw [← read,D.edge_dist] at cmp
  obtain ⟨k,hk⟩ := Boundary.lift v u
  refine ⟨v-k*(2*π),⟨x,y,e,?_⟩,hk.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))⟩
  rw [← zsmul_eq_mul,D.edge_periodic.sub_zsmul_eq,read]

theorem split_mid {D : Pointed V} {r : ℝ} (mesh : D.Mesh r) (pos : 0 < r) (u : ℝ) :
    (∃ t, Mid D t ∧ t < u ∧ |t-u| ≤ 5*r) ∧ (∃ t, Mid D t ∧ u < t ∧ |t-u| ≤ 5*r) := by
  obtain ⟨a,ma,ha⟩ := nearer_mid mesh (u-3*r)
  obtain ⟨b,mb,hb⟩ := nearer_mid mesh (u+3*r)
  rw [abs_le] at ha hb
  exact ⟨⟨a,ma,by linarith,by rw [abs_le];constructor <;> linarith⟩,
    ⟨b,mb,by linarith,by rw [abs_le];constructor <;> linarith⟩⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
