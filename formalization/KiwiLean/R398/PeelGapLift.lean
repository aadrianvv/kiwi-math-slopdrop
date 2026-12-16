import KiwiLean.R398.PeelOrientation

/-!
# From a retained arc to an actual degree-one correspondence

On the entire replacement arc the correspondence is allowed to
collapse to the old tip. Its lift is monotone, including the jumps at
the endpoints. In particular no extension of the old marked boundary
homeomorphism across a discarded component is assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p) {r h : ℝ}

def raw (t : ℝ) := if t ≤ G.a then 0 else if t < G.b then G.pos t else 2*π

theorem raw_bounds (t : ℝ) : G.raw t ∈ Icc 0 (2*π) := by
  unfold raw
  split_ifs with early mid
  · exact left_mem_Icc.mpr two_pi_pos.le
  · exact Ioo_subset_Icc_self (G.bounds ⟨lt_of_not_ge early,mid⟩)
  · exact right_mem_Icc.mpr two_pi_pos.le

theorem raw_mono (mono : StrictMonoOn G.pos (Ioo G.a G.b)) : Monotone G.raw := by
  intro s t st
  by_cases early : s ≤ G.a
  · rw [raw,ite_eq_left early]
    exact (G.raw_bounds _).1
  have above := lt_of_not_ge early
  have late := above.trans_le st
  by_cases mid : t < G.b
  · rw [raw,raw,ite_eq_right early,ite_eq_right late.not_ge,ite_eq_left mid,ite_eq_left (st.trans_lt mid)]
    exact mono.monotoneOn ⟨above,st.trans_lt mid⟩ ⟨late,mid⟩ st
  rw [show G.raw t = 2*π by rw [raw,ite_eq_right late.not_ge,ite_eq_right mid]]
  exact (G.raw_bounds _).2

theorem raw_edges {t : ℝ} (ht : t ∈ Ico G.a (G.a+2*π)) :
    G.E.edge t = D.edge (G.raw t) ∨ (G.E.edge t ∈ tile p ∧ D.edge (G.raw t) ∈ tile p) := by
  have last : D.edge (2*π) ∈ tile p := by
    rw [show 2*π = 0+2*π by ring,D.edge_periodic]
    exact G.start
  unfold raw
  split_ifs with low mid
  · rw [low.antisymm ht.1]
    exact Or.inr ⟨G.on_left,G.start⟩
  · exact Or.inl (G.agree ⟨lt_of_not_ge low,mid⟩).symm
  · exact Or.inr ⟨by
      by_contra off
      exact mid (((G.kept t (Ico_subset_Icc_self ht)).mp off).2),last⟩

def A (t : ℝ) := G.raw (toIcoMod two_pi_pos G.a t) + toIcoDiv two_pi_pos G.a t • (2*π)

theorem cycle (t : ℝ) : G.A (t+2*π) = G.A t + 2*π := by
  rw [A,A,toIcoMod_add_right,toIcoDiv_add_right,add_smul,one_smul,add_assoc]

theorem monotone (mono : StrictMonoOn G.pos (Ioo G.a G.b)) : Monotone G.A := by
  intro s t st
  have ls := (sub_toIcoDiv_zsmul_mem_Ico two_pi_pos G.a s).1
  have ht := (sub_toIcoDiv_zsmul_mem_Ico two_pi_pos G.a t).2
  unfold A
  rcases lt_trichotomy (toIcoDiv two_pi_pos G.a s) (toIcoDiv two_pi_pos G.a t) with lt|eq|gt
  · have le : (toIcoDiv two_pi_pos G.a s : ℝ) + 1 ≤ toIcoDiv two_pi_pos G.a t := by
      exact_mod_cast Int.add_one_le_of_lt lt
    rw [zsmul_eq_mul,zsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right le two_pi_pos.le,
      (G.raw_bounds (toIcoMod two_pi_pos G.a s)).2,(G.raw_bounds (toIcoMod two_pi_pos G.a t)).1]
  · unfold toIcoMod
    rw [eq]
    exact add_le_add_left (G.raw_mono mono (sub_le_sub_right st _)) _
  · have le : (toIcoDiv two_pi_pos G.a t : ℝ) + 1 ≤ toIcoDiv two_pi_pos G.a s := by
      exact_mod_cast Int.add_one_le_of_lt gt
    rw [zsmul_eq_mul] at ls ht
    linarith only [mul_le_mul_of_nonneg_right le two_pi_pos.le,st,ls,ht]

theorem edge_match (t : ℝ) :
    G.E.edge t = D.edge (G.A t) ∨ (G.E.edge t ∈ tile p ∧ D.edge (G.A t) ∈ tile p) := by
  rw [A,D.edge_periodic.zsmul]
  have raw := G.raw_edges (toIcoMod_mem_Ico two_pi_pos G.a t)
  unfold toIcoMod at raw ⊢
  rwa [G.E.edge_periodic.sub_zsmul_eq] at raw

def exchange (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h)
    {t : ℝ} (finish : G.E.edge t ∈ tile p) : Exchange D (G.E.repoint t) p where
  finite := G.dom.1
  zero := G.dom.2.1
  member := G.member
  kept := rfl
  start := D.edge_zero ▸ G.start
  finish := finish
  A := G.A
  mono := G.monotone (G.orientation mesh rp sm)
  cycle := G.cycle
  matchEdge s := by
    have same := G.edge_match s
    rw [Pointed.edge, G.axis] at same
    exact same

end Gap

theorem exchange_exists {V : Set Site} (charts : DomainCharts)
    (D : Pointed V) (dom : Domain V) {p : Site} (member : p ∈ V)
    (start : D.edge 0 ∈ tile p) (ne : (0:Site) ≠ p) (boundary : ∃ y ∉ V, adjacent p y)
    {r h : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) :
    ∃ E : Pointed (keep V p), Nonempty (Exchange D E p) := by
  obtain ⟨G⟩ := Gap.exists_gap charts D dom member start ne boundary
  exact ⟨G.E.repoint G.a,⟨G.exchange mesh rp sm G.on_left⟩⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
