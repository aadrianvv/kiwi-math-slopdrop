import KiwiLean.R412.CoherentQuotient

/-!
# R412 §§3–5: joining charts directly at a cluster

The base incidence graph is simple. Each directed link has an opposite
orientation and its own gate at the source cluster. Two consecutive
links can fail to be a legal turn only if they cancel. This file records
the local metric inequalities used in this dichotomy and implements the
corresponding operation on full charts. No infinite tree is needed.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

variable {X B L : Type*}

theorem pdist_zero (D : PseudoMetricSpace X) (x : X) : pdist D x x = 0 :=
  @dist_self X D x

theorem pdist_sym (D : PseudoMetricSpace X) (x y : X) : pdist D x y = pdist D y x :=
  @dist_comm X D x y

theorem pdist_tri (D : PseudoMetricSpace X) (x y z : X) :
    pdist D x z ≤ pdist D x y + pdist D y z := @dist_triangle X D x y z

theorem pdist_nn (D : PseudoMetricSpace X) (x y : X) : 0 ≤ pdist D x y := by
  have := pdist_tri D x y x
  rw [pdist_zero,pdist_sym D y x] at this
  linarith

/-- A directed presentation of the simple link graph. Each gate is an
auxiliary point in X at the source-side endpoint of the link. -/
structure Atlas (X B L : Type*) where
  graph : Links B L
  tag : X → B
  rev : L → L
  rev_rev : ∀ e, rev (rev e) = e
  src_rev : ∀ e, graph.src (rev e) = graph.dst e
  simple : ∀ e f, graph.src e = graph.src f → graph.dst e = graph.dst f → e = f
  gate : L → X
  gate_tag : ∀ e, tag (gate e) = graph.src e

namespace Atlas

variable (A : Atlas X B L)

def head (e : L) := A.gate (A.rev e)

@[simp] theorem head_tag (e : L) : A.tag (A.head e) = A.graph.dst e :=
  (A.gate_tag _).trans (A.src_rev _)

theorem dst_rev (e : L) : A.graph.dst (A.rev e) = A.graph.src e :=
  (A.src_rev _).symm.trans (congrArg A.graph.src (A.rev_rev _))

def path (x y : X) (p : Route L) := p.valid A.graph (A.tag x) (A.tag y)

theorem forward {e f : L} (h : A.graph.dst e = A.graph.src f)
    (hne : f ≠ A.rev e) : A.graph.next e f :=
  ⟨h,fun he => hne (A.simple f (A.rev e) (h.symm.trans (A.src_rev e).symm)
    (he.symm.trans (A.dst_rev e).symm))⟩

end Atlas

namespace Route

/-- The first link remaining after the leading one of a long chart. -/
def following : List L → L → L
  | [], l => l
  | g :: _, _ => g

/-- The nonempty suffix of a chart with first link removed. -/
def suffix : List L → L → Route L
  | [], l => .single l
  | g :: t, l => .many g t l

/-- Insert an incoming link or cancel the reverse link at the front. -/
def prepend [DecidableEq L] (rev : L → L) (e : L) : Route L → Route L
  | .stay => .single e
  | .single f => if f = rev e then .stay else .many e [] f
  | .many f p l => if f = rev e then suffix p l else .many e (f :: p) l

end Route

open Route

variable {A : Atlas X B L} {x y z : X} {e f l : L} {p : List L} {q : Route L}

theorem Atlas.suffix_valid (h : A.path y z (.many f p l)) :
    A.graph.dst f = A.graph.src (following p l) ∧
      A.path (A.gate (following p l)) z (suffix p l) := by
  cases p with
  | nil => exact ⟨h.2.2.1,(A.gate_tag _).symm,h.2.1⟩
  | cons g t => exact ⟨h.2.2.1.1,(A.gate_tag _).symm,h.2.1,h.2.2.2⟩

theorem Atlas.prepend_valid [DecidableEq L] (he : A.path x y (.single e)) (hq : A.path y z q) :
    A.path x z (prepend A.rev e q) := by
  cases q with
  | stay => exact ⟨he.1,he.2.trans hq⟩
  | single f =>
    rw [prepend]
    split
    · rename_i h
      subst f
      exact he.1.symm.trans ((A.dst_rev e).symm.trans hq.2)
    · exact ⟨he.1,hq.2,A.forward (he.2.trans hq.1.symm) (by assumption)⟩
  | many f p l =>
    rw [prepend]
    split
    · rename_i h
      subst f
      obtain ⟨h₁,h₂⟩ := suffix_valid hq
      have hh : A.tag x = A.tag (A.gate (following p l)) :=
        he.1.symm.trans ((A.dst_rev e).symm.trans (h₁.trans (A.gate_tag _).symm))
      unfold path
      rw [hh]
      exact h₂
    · exact ⟨he.1,hq.2.1,A.forward (he.2.trans hq.1.symm) (by assumption),hq.2.2⟩

/-- The local inequalities at one junction or one backtrack. They are
derived below from independent edge and cluster pseudometrics. -/
structure LocalMetric (A : Atlas X B L) where
  home : B → PseudoMetricSpace X
  hop : L → X → X → ℝ
  hop_nn : ∀ e x y, 0 ≤ hop e x y
  hop_rev : ∀ e x y, hop e x y = hop (A.rev e) y x
  left : ∀ e x y z, hop e x z ≤ pdist (home (A.graph.src e)) x y + hop e y z
  right : ∀ e x y z, hop e x z ≤ hop e x y + pdist (home (A.graph.dst e)) y z
  cancel : ∀ e x y z, pdist (home (A.graph.src e)) x z ≤ hop e x y + hop (A.rev e) y z
  turn : ∀ e f, A.graph.next e f → ∀ x y z,
    hop e x (A.head e) + pdist (home (A.graph.dst e)) (A.head e) (A.gate f) +
      hop f (A.gate f) z ≤ hop e x y + hop f y z

namespace LocalMetric

def chart (M : LocalMetric A) : ChartCost X L where
  stay x y := pdist (M.home (A.tag x)) x y
  single := M.hop
  start e x := M.hop e x (A.head e)
  stop f z := M.hop f (A.gate f) z
  turn e f := pdist (M.home (A.graph.dst e)) (A.head e) (A.gate f)
  link e := M.hop e (A.gate e) (A.head e)
  turn_nonneg _ _ := pdist_nn _ _ _
  link_nonneg _ := M.hop_nn _ _ _

variable (M : LocalMetric A)

theorem decompose (y z : X) (f : L) (p : List L) (l : L) :
    M.chart.cost y z (.many f p l) =
      M.hop f y (A.head f) +
        pdist (M.home (A.graph.dst f)) (A.head f) (A.gate (following p l)) +
      M.chart.cost (A.gate (following p l)) z (suffix p l) := by
  cases p <;> simp only [chart,ChartCost.cost,Interior.charge,suffix,following]
  ring

theorem same_le (hxy : A.tag x = A.tag y) (hq : A.path y z q) :
    M.chart.cost x z q ≤ pdist (M.home (A.tag x)) x y + M.chart.cost y z q := by
  cases q with
  | stay =>
    change pdist (M.home (A.tag x)) x z ≤ _ + pdist (M.home (A.tag y)) y z
    rw [← hxy]
    exact pdist_tri _ _ _ _
  | single f =>
    rw [hxy,← hq.1]
    exact M.left _ _ _ _
  | many f p l =>
    rw [decompose,decompose,hxy,← hq.1]
    linarith [M.left f x y (A.head f)]

theorem prepend_le [DecidableEq L] (he : A.path x y (.single e)) (hq : A.path y z q) :
    M.chart.cost x z (prepend A.rev e q) ≤ M.hop e x y + M.chart.cost y z q := by
  cases q with
  | stay =>
    change M.hop e x z ≤ _ + pdist (M.home (A.tag y)) y z
    rw [← he.2]
    exact M.right _ _ _ _
  | single f =>
    rw [prepend]
    split
    · rename_i h
      subst f
      change pdist (M.home (A.tag x)) x z ≤ _
      rw [← he.1]
      exact M.cancel _ _ _ _
    · rename_i h
      rw [decompose]
      exact M.turn e f (A.forward (he.2.trans hq.1.symm) h) x y z
  | many f p l =>
    rw [prepend]
    split
    · rename_i h
      subst f
      obtain ⟨h₁,h₂⟩ := Atlas.suffix_valid hq
      have htag : A.tag x = A.tag (A.gate (following p l)) :=
        he.1.symm.trans ((A.dst_rev e).symm.trans (h₁.trans (A.gate_tag _).symm))
      have hh := M.same_le htag h₂
      rw [← he.1] at hh
      rw [decompose,A.dst_rev]
      have h₃ := pdist_tri (M.home (A.graph.src e)) x (A.head (A.rev e)) (A.gate (following p l))
      linarith [M.cancel e x y (A.head (A.rev e))]
    · rename_i h
      rw [decompose,decompose]
      change _ + M.chart.cost (A.gate f) z (.many f p l) ≤ _
      rw [decompose]
      simp only [following]
      linarith [M.turn e f (A.forward (he.2.trans hq.1.symm) h) x y (A.head f)]

end LocalMetric

end KiwiLean.R412
