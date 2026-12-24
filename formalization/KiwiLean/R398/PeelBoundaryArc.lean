import KiwiLean.R398.PeelBoundaryCircle

/-!
# Connected contact becomes a single replacement arc

A cut away from a compact connected boundary set identifies that set
with a closed interval in the angular coordinate. The base point of
the original coordinate system need not avoid the contact.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem tile_compact (p : Site) : IsCompact (tile p) :=
  (isCompact_closedBall (center p) 1).of_isClosed_subset (tile_closed p)
    (fun _ h => mem_closedBall.mpr (tile_bound h))

namespace Pointed

variable {V : Set Site} (D : Pointed V)

def repoint (s : ℝ) : Pointed V where
  toDiskMap := D.toDiskMap
  d := D.d * direction s
  unit := by rw [norm_mul,D.unit,Boundary.unit,one_mul]

theorem repoint_edge (s t : ℝ) : (D.repoint s).edge t = D.edge (s+t) := by
  have add : direction (s+t) = direction s * direction t := ray_add s t
  change D.map (D.d * direction s * direction t) = D.map (D.d * direction (s+t))
  rw [add,mul_assoc]

theorem cut_arc {K : Set ℂ} (sub : K ⊆ frontier (tileRegion V)) (closed : IsCompact K)
    (conn : IsPreconnected K) (nontrivial : ∃ x ∈ K, ∃ y ∈ K, x ≠ y)
    (cut : D.edge 0 ∉ K) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 2*π ∧ K = D.edge '' Icc a b := by
  obtain ⟨x,hx,y,hy,ne⟩ := nontrivial
  have c := D.offset_cont sub cut
  obtain ⟨p,hp,low⟩ := closed.exists_isMinOn ⟨x,hx⟩ c
  obtain ⟨q,hq,high⟩ := closed.exists_isMaxOn ⟨y,hy⟩ c
  refine ⟨D.offset p,D.offset q,D.offset_pos p,?_,
    D.offset_lt (sub hq) (fun eq => cut (eq ▸ hq)),?_⟩
  · have le : D.offset p ≤ D.offset q := low hq
    refine le.lt_of_ne (fun eq => ne ?_)
    have eq' : D.offset x = D.offset y := by
      exact le_antisymm ((high hx).trans (eq.ge.trans (low hy)))
        ((high hy).trans (eq.ge.trans (low hx)))
    rw [← D.edge_offset (sub hx),eq',D.edge_offset (sub hy)]
  · refine Subset.antisymm (fun z hz =>
      ⟨D.offset z,⟨low hz,high hz⟩,D.edge_offset (sub hz)⟩) ?_
    rintro z ⟨t,ht,rfl⟩
    obtain ⟨w,hw,rfl⟩ := conn.intermediate_value hp hq c ht
    rwa [D.edge_offset (sub hw)]

theorem full_arc {K : Set ℂ} (sub : K ⊆ frontier (tileRegion V)) (closed : IsCompact K)
    (conn : IsPreconnected K) (nontrivial : ∃ x ∈ K, ∃ y ∈ K, x ≠ y)
    (proper : ∃ z ∈ frontier (tileRegion V), z ∉ K) :
    ∃ a b : ℝ, a < b ∧ b < a+2*π ∧ K = D.edge '' Icc a b := by
  obtain ⟨z,hz,off⟩ := proper
  let s := D.offset z
  have cut : (D.repoint s).edge 0 ∉ K := by
    rwa [D.repoint_edge,add_zero,show s = D.offset z from rfl,D.edge_offset hz]
  obtain ⟨a,b,ap,ab,top,eq⟩ := (D.repoint s).cut_arc sub closed conn nontrivial cut
  refine ⟨s+a,s+b,by linarith only [ab],by linarith only [top,ap],?_⟩
  rw [eq]
  apply Subset.antisymm
  · rintro w ⟨t,h,rfl⟩
    exact ⟨s+t,⟨add_le_add_right h.1 _,add_le_add_right h.2 _⟩,(D.repoint_edge s t).symm⟩
  · rintro w ⟨t,h,rfl⟩
    refine ⟨t-s,⟨by linarith only [h.1],by linarith only [h.2]⟩,?_⟩
    rw [D.repoint_edge,add_sub_cancel]

theorem gap {K : Set ℂ} {s t : ℝ} (st : s < t) (short : t < s+2*π)
    (eq : K = D.edge '' Icc s t) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < 2*π ∧ a < b ∧ b < a+2*π ∧
      ∀ u ∈ Icc a (a+2*π), D.edge u ∉ K ↔ u ∈ Ioo a b := by
  obtain ⟨k,⟨l,h⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at h
  let m := k • (2*π)
  refine ⟨t-m,s+2*π-m,l,h,by linarith only [short],by linarith only [st],?_⟩
  intro u hu
  rw [eq]
  have period : D.edge (u+m-2*π) = D.edge u := by
    rw [D.edge_periodic.sub_eq,show m = k • (2*π) from rfl,D.edge_periodic.zsmul k]
  constructor
  · intro off
    refine ⟨hu.1.lt_of_ne ?_,lt_of_not_ge ?_⟩
    · intro first
      apply off
      refine ⟨t,⟨st.le,le_rfl⟩,?_⟩
      rw [← first,show m = k • (2*π) from rfl,D.edge_periodic.sub_zsmul_eq]
    · intro late
      exact off ⟨u+m-2*π,⟨by linarith only [late],by linarith only [hu.2]⟩,period⟩
  · rintro h ⟨v,hv,same⟩
    have eq : v = u+m := by
      apply turn_injective (by rw [abs_lt];constructor <;> linarith only [hv.1,hv.2,h.1,h.2])
      have add : D.edge (u+m) = D.edge u := D.edge_periodic.zsmul k u
      rw [← D.relative_edge,← D.relative_edge,add,same]
    linarith only [h.1,hv.2,eq]

end Pointed

theorem retained_interval {V : Set Site} {p : Site} (D : Domain V)
    (hp : p ∈ V) (ne : (0:Site) ≠ p) (boundary : ∃ y ∉ V, adjacent p y)
    (E : Pointed (keep V p)) (J : DiskMap (rejoin V p)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < 2*π ∧ a < b ∧ b < a+2*π ∧
      ∀ u ∈ Icc a (a+2*π), E.edge u ∉ tile p ↔ u ∈ Ioo a b := by
  obtain ⟨x,_,_,one,two,dist⟩ := contact_nontrivial D hp ne
  obtain ⟨z,hz,off⟩ := contact_proper (kept_domain D hp ne boundary)
  have subset : contact V p ⊆ frontier (tileRegion (keep V p)) := by
    rw [contact_frontier]
    exact inter_subset_left
  have diff : transverse x p ≠ middle x p :=
    dist_ne_zero.mp (ne_of_eq_of_ne dist (by norm_num))
  obtain ⟨s,t,st,short,eq⟩ := E.full_arc subset ((tile_compact p).inter_left (closed_all _))
    (contact_connected E.toDiskMap J) ⟨_,two,_,one,diff⟩ ⟨z,hz,fun h => off h.2⟩
  obtain ⟨a,b,ap,top,ab,hi,h⟩ := E.gap st short eq
  refine ⟨a,b,ap,top,ab,hi,fun u hu => ?_⟩
  simpa only [contact_frontier,mem_inter_iff,E.edge_mem u,true_and] using h u hu

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
