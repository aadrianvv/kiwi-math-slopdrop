import KiwiLean.R398.PeelGapLift

/-!
# Both endpoint values, including a cut at a tip

Taking the closure of the graph keeps track of which endpoint has
offset zero and which has offset a full turn. They may not be
identified: the retained interval is shorter than a turn and its two
endpoints are distinct physical points.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p)

def trace := closure ((fun t => (t,G.pos t)) '' Ioo G.a G.b)

theorem trace_bound : G.trace ⊆ Icc G.a G.b ×ˢ Icc (0:ℝ) (2*π) := by
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  rintro w ⟨t,ht,rfl⟩
  exact ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self (G.bounds ht)⟩

theorem trace_connected : IsPreconnected G.trace :=
  (isPreconnected_Ioo.image _ (continuousOn_id.prodMk G.cont)).closure

theorem trace_closed : IsCompact G.trace :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure G.trace_bound

theorem trace_all : Icc G.a G.b ⊆ Prod.fst '' G.trace := by
  rw [← closure_Ioo G.ab.ne]
  exact closure_minimal (fun t ht =>
    ⟨(t,G.pos t),subset_closure ⟨t,ht,rfl⟩,rfl⟩) (G.trace_closed.image continuous_fst).isClosed

theorem trace_edge : G.trace ⊆ {w | D.edge w.2 = G.E.edge w.1} := by
  refine closure_minimal ?_ (isClosed_eq (D.edge_cont.comp continuous_snd)
    (G.E.edge_cont.comp continuous_fst))
  rintro w ⟨t,ht,rfl⟩
  exact G.agree ht

theorem trace_low (mono : StrictMonoOn G.pos (Ioo G.a G.b))
    {u : ℝ} (hu : (G.a,u) ∈ G.trace) {t : ℝ} (ht : t ∈ Ioo G.a G.b) : u < G.pos t := by
  obtain ⟨s,sa,st⟩ := exists_between ht.1
  have hs : s ∈ Ioo G.a G.b := ⟨sa,st.trans ht.2⟩
  have cut : G.trace ⊆ {w | s ≤ w.1} ∪ {w | w.2 ≤ G.pos s} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_snd continuous_const))
    rintro w ⟨v,hv,rfl⟩
    exact (le_total s v).imp id (mono.monotoneOn hv hs)
  exact lt_of_le_of_lt ((cut hu).resolve_left sa.not_ge) (mono hs ht st)

theorem trace_high (mono : StrictMonoOn G.pos (Ioo G.a G.b))
    {v : ℝ} (hv : (G.b,v) ∈ G.trace) {t : ℝ} (ht : t ∈ Ioo G.a G.b) : G.pos t < v := by
  obtain ⟨s,st,sb⟩ := exists_between ht.2
  have hs : s ∈ Ioo G.a G.b := ⟨ht.1.trans st,sb⟩
  have cut : G.trace ⊆ {w | w.1 ≤ s} ∪ {w | G.pos s ≤ w.2} := by
    refine closure_minimal ?_ ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_snd))
    rintro w ⟨z,hz,rfl⟩
    exact (le_total z s).imp id (mono.monotoneOn hs hz)
  exact lt_of_lt_of_le (mono ht hs st) ((cut hv).resolve_left sb.not_ge)

theorem trace_eq {a b : ℝ} (h : (a,b) ∈ G.trace) : D.edge b = G.E.edge a := by
  have cmp := G.trace_edge h
  change D.edge b = G.E.edge a at cmp
  exact cmp

theorem trace_limits {a b : ℝ} (h : (a,b) ∈ G.trace) :
    a ∈ Icc G.a G.b ∧ b ∈ Icc 0 (2*π) := by
  have bd := G.trace_bound h
  exact bd

theorem trace_interior {u v w t : ℝ} (hu : (G.a,u) ∈ G.trace)
    (hv : (G.b,v) ∈ G.trace) (hw : w ∈ Ioo u v) (hit : (t,w) ∈ G.trace) :
    t ∈ Ioo G.a G.b := by
  have mem : t ∈ Icc G.a G.b := (G.trace_limits hit).1
  have low : 0 ≤ u := (G.trace_limits hu).2.1
  have high : v ≤ 2*π := (G.trace_limits hv).2.2
  have same : D.edge w = G.E.edge t := G.trace_eq hit
  have inside : w ∈ Ioo 0 (2*π) := ⟨low.trans_lt hw.1,hw.2.trans_le high⟩
  constructor
  · refine lt_of_le_of_ne mem.1 fun eq => hw.1.ne ?_
    have e : D.edge u = G.E.edge G.a := G.trace_eq hu
    exact D.edge_inj (a := u) (b := w) (by linarith only [inside.2,low])
      (left_mem_Icc.mpr hw.1.le) (right_mem_Icc.mpr hw.1.le)
      (e.trans (by rw [eq,same]))
  · refine lt_of_le_of_ne mem.2 fun eq => hw.2.ne ?_
    have e : D.edge v = G.E.edge G.b := G.trace_eq hv
    exact D.edge_inj (a := w) (b := v) (by linarith only [inside.1,high])
      (left_mem_Icc.mpr hw.2.le) (right_mem_Icc.mpr hw.2.le)
      (same.trans (by rw [eq,e]))

theorem trace_image {u v : ℝ} (hu : (G.a,u) ∈ G.trace) (hv : (G.b,v) ∈ G.trace)
    {w : ℝ} (hw : w ∈ Ioo u v) : w ∈ G.pos '' Ioo G.a G.b := by
  have mid : Icc u v ⊆ Prod.snd '' G.trace :=
    G.trace_connected.intermediate_value (f := Prod.snd) (a := (G.a,u)) (b := (G.b,v)) hu hv continuous_snd.continuousOn
  obtain ⟨⟨t,w'⟩,hit,eq⟩ := mid (Ioo_subset_Icc_self hw)
  change w' = w at eq
  subst w'
  have interior := G.trace_interior hu hv hw hit
  have same : D.edge w = G.E.edge t := G.trace_eq hit
  have low : 0 ≤ u := (G.trace_limits hu).2.1
  have high : v ≤ 2*π := (G.trace_limits hv).2.2
  have inside : w ∈ Ioc 0 (2*π) := ⟨low.trans_lt hw.1,hw.2.le.trans high⟩
  refine ⟨t,interior,?_⟩
  rw [pos,← same,D.offset_edge inside]

end Gap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
