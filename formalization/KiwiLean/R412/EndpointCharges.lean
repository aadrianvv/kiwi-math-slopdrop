import KiwiLean.R412.StarMetrics
import KiwiLean.R412.QuotientProfiles

/-!
# R412 §5: actual chart charges seen from a fixed base edge

The two-copy alternative is derived on the chart, not imposed on the
quotient metric. Long links have two possible active tags. A short
edge belongs to a single cluster: at each exit from that cluster its
projection is one of its endpoints. No cost comparison between noises
on two different copies is used.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

variable {X B L J : Type*} {A : Atlas X B L}

/-- Direct comparison or two contributions, possibly at different ends. -/
def EndpointCharge (D : PseudoMetricSpace X) (u v x y : X) (t : ℝ) : Prop :=
  pdist D x y ≤ t ∨ ∃ p q, (p = u ∨ p = v) ∧ (q = u ∨ q = v) ∧
    pdist D x p + pdist D y q ≤ t

theorem EndpointCharge.to_comparison [Fintype J] {D : PseudoMetricSpace X}
    (N : Net X J) {x y : X} {b t d : ℝ} (hb : 0 ≤ b)
    (h : EndpointCharge D N.left N.right x y d) (hd : d ≤ t)
    (hcontrol : ∀ z w, N.direct z w (b*pdist D z w)) :
    N.comparison x y (b*t) := by
  rcases h with h | ⟨p,q,hp,hq,hc⟩
  · have hh := mul_le_mul_of_nonneg_left (h.trans hd) hb
    exact Or.inl ⟨(hcontrol x y).1.trans hh,fun j => ((hcontrol x y).2 j).trans hh⟩
  · have hh := mul_le_mul_of_nonneg_left (hc.trans hd) hb
    rw [mul_add] at hh
    exact Or.inr ⟨p,q,hp,hq,(add_le_add (hcontrol x p).1 (hcontrol y q).1).trans hh,
      fun j => (add_le_add ((hcontrol x p).2 j) ((hcontrol y q).2 j)).trans hh⟩

namespace Interior

theorem charge_nn {turn : L → L → ℝ} {link : L → ℝ}
    (ht : ∀ e f, 0 ≤ turn e f) (hl : ∀ e, 0 ≤ link e) (e f : L) (p : List L) :
    0 ≤ charge turn link e p f := by
  induction p generalizing e with
  | nil => exact ht _ _
  | cons g p ih => exact add_nonneg (add_nonneg (ht _ _) (hl _)) (ih g)

end Interior

namespace StarData

variable [Fintype L] [DecidableEq L] (S : StarData A)
  {x y u v : X} {q : Route L} {e f : L}

theorem tail_nn (e : L) (x : X) : 0 ≤ S.tail e x := pdist_nn _ _ _

theorem link_le_hop (e : L) (x y : X) : pdist (S.edge e) x y ≤ S.hop e x y :=
  (le_add_of_nonneg_left (S.tail_nn e x)).trans (le_add_of_nonneg_right (S.tail_nn _ _))

theorem ends_le (e : L) (x y : X) : S.tail e x + S.tail (A.rev e) y ≤ S.hop e x y :=
  add_le_add_left (le_add_of_nonneg_right (pdist_nn _ _ _)) _

theorem tail_le (e : L) (x y : X) : S.tail e x ≤ S.hop e x y :=
  (le_add_of_nonneg_right (S.tail_nn _ _)).trans (S.ends_le e x y)

private theorem many_le (x y : X) (e f : L) (p : List L) :
    S.hop e x (A.head e) + S.hop (A.rev f) y (A.head (A.rev f)) ≤
      S.localMetric.chart.cost x y (.many e p f) := by
  rw [S.hop_rev (A.rev f),A.rev_rev]
  have h : A.head (A.rev f) = A.gate f := congrArg A.gate (A.rev_rev f)
  rw [h]
  exact add_le_add_left (le_add_of_nonneg_right (Interior.charge_nn
    S.localMetric.chart.turn_nonneg S.localMetric.chart.link_nonneg e f p)) _

/-- Only the two end stars are needed for a remote comparison. -/
private theorem remote {D : PseudoMetricSpace X} {l : L} {p : List L} {support : X → Prop}
    (hx : support x) (hy : support y) (h : A.path x y (.many e p l))
    (entrance : ∀ z, support z → ∀ g, A.graph.src g = A.tag z →
      ∃ w, (w = u ∨ w = v) ∧ pdist D z w ≤ S.hop g z (A.head g)) :
    EndpointCharge D u v x y (S.localMetric.chart.cost x y (.many e p l)) := by
  obtain ⟨a,ha,ha'⟩ := entrance x hx e h.1
  obtain ⟨b,hb,hb'⟩ := entrance y hy (A.rev l) ((A.src_rev l).trans h.2.1)
  exact Or.inr ⟨a,b,ha,hb,(add_le_add ha' hb').trans (S.many_le _ _ _ _ _)⟩

omit [Fintype L] [DecidableEq L] in
def incident (A : Atlas X B L) (e : L) (x : X) :=
  A.tag x = A.graph.src e ∨ A.tag x = A.graph.dst e

/-- For any outgoing link f either it is the requested edge (in one
of its two orientations) or the remaining star pays the endpoint cost. -/
private theorem incident_charge (hx : incident A e x) (hf : A.graph.src f = A.tag x) :
    ((∀ z w, pdist (S.edge e) z w = pdist (S.edge f) z w) ∧
      (A.head f = A.gate e ∨ A.head f = A.head e)) ∨
    ∃ z, (z = A.gate e ∨ z = A.head e) ∧ pdist (S.edge e) x z ≤ S.tail f x := by
  rcases hx with hx|hx
  · by_cases h : e = f
    · subst f
      exact Or.inl ⟨fun _ _ => rfl,Or.inr rfl⟩
    right
    refine ⟨A.gate e,Or.inl rfl,?_⟩
    exact (le_add_of_nonneg_left (pdist_nn _ _ _)).trans
      (S.tail_lower (hf.trans hx).symm h x)
  · by_cases h : A.rev e = f
    · subst f
      exact Or.inl ⟨fun _ _ => (S.reverse _ _ _).symm,Or.inl (congrArg A.gate (A.rev_rev e))⟩
    right
    refine ⟨A.head e,Or.inr rfl,?_⟩
    have hh := S.tail_lower ((A.src_rev e).trans (hf.trans hx).symm) h x
    rw [S.reverse] at hh
    exact (le_add_of_nonneg_left (pdist_nn _ _ _)).trans hh

/-- The different-copy alternative for a long edge, on *any* reduced
chart of a pair of rows in its two incident clusters. -/
theorem long_charge (hx : incident A e x) (hy : incident A e y) (h : A.path x y q) :
    EndpointCharge (S.edge e) (A.gate e) (A.head e) x y (S.localMetric.chart.cost x y q) := by
  cases q with
  | stay =>
    left
    change pdist (S.edge e) x y ≤ pdist (S.home (A.tag x)) x y
    rcases hx with h'|h'
    · rw [h',S.split]
      exact le_add_of_nonneg_left (pdist_nn _ _ _)
    · rw [h',← A.src_rev e,S.split,S.reverse]
      exact le_add_of_nonneg_left (pdist_nn _ _ _)
  | single f =>
    rcases S.incident_charge hx h.1 with ⟨he,_⟩|⟨a,ha,ha'⟩
    · left
      rw [he x y]
      exact S.link_le_hop _ _ _
    rcases S.incident_charge hy ((A.src_rev f).trans h.2) with ⟨he,_⟩|⟨b,hb,hb'⟩
    · left
      rw [he x y,S.reverse]
      exact S.link_le_hop _ _ _
    exact Or.inr ⟨a,b,ha,hb,(add_le_add ha' hb').trans (S.ends_le _ _ _)⟩
  | many f p l =>
    apply S.remote hx hy h
    intro z hz g hg
    rcases S.incident_charge hz hg with ⟨he,hd⟩|⟨a,ha,ha'⟩
    · exact ⟨A.head g,hd,(he _ _).trans_le (S.link_le_hop _ _ _)⟩
    · exact ⟨a,ha,ha'.trans (S.tail_le _ _ _)⟩

/-- A short-edge coordinate is bounded by the local short-tree sum.
At any gateway in its cluster it takes an endpoint value. -/
theorem short_charge {D : PseudoMetricSpace X} {c : B}
    (hshort : ∀ z w, pdist D z w ≤ pdist (S.short c) z w)
    (hgate : ∀ f, A.graph.src f = c → ∃ z, (z = u ∨ z = v) ∧ pdist D (A.gate f) z = 0)
    (hx : A.tag x = c) (hy : A.tag y = c) (h : A.path x y q) :
    EndpointCharge D u v x y (S.localMetric.chart.cost x y q) := by
  have one (z : X) (hz : A.tag z = c) (f : L) (hf : A.graph.src f = A.tag z) :
      ∃ p, (p = u ∨ p = v) ∧ pdist D z p ≤ S.tail f z := by
    obtain ⟨w,hw,he⟩ := hgate f (hf.trans hz)
    refine ⟨w,hw,?_⟩
    have ht := pdist_tri D z (A.gate f) w
    rw [he,add_zero] at ht
    refine (ht.trans (hshort _ _)).trans ?_
    unfold tail other
    rw [partial_dist,hf,hz]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => pdist_nn _ _ _)
  cases q with
  | stay =>
    left
    change pdist D x y ≤ pdist (S.home (A.tag x)) x y
    unfold home
    rw [partial_dist,hx]
    exact (hshort _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => pdist_nn _ _ _))
  | single f =>
    obtain ⟨a,ha,ha'⟩ := one x hx f h.1
    obtain ⟨b,hb,hb'⟩ := one y hy (A.rev f) ((A.src_rev f).trans h.2)
    exact Or.inr ⟨a,b,ha,hb,(add_le_add ha' hb').trans (S.ends_le _ _ _)⟩
  | many f p l =>
    apply S.remote (support := fun z => A.tag z = c) hx hy h
    intro z hz g hg
    obtain ⟨a,ha,ha'⟩ := one z hz g hg
    exact ⟨a,ha,ha'.trans (S.tail_le _ _ _)⟩

end StarData
end KiwiLean.R412
