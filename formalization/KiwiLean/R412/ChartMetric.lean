import KiwiLean.R412.StarCharts

/-!
# R412 §§4–5: the coherent minimum without any covering-space premise

Freely concatenate moves within a cluster and moves across a link.
Each itinerary costs a vector, with one entry per family of local
metrics. Normalize it by prepending the moves to the tail one at a
time. The same normalized route works for every entry, which makes the
minimum of the maximum a pseudometric.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

open Route

variable {X B L I : Type*} {A : Atlas X B L}

inductive Itinerary (M : I → LocalMetric A) : X → X → (I → ℝ) → Prop
  | stay {x y : X} (h : A.tag x = A.tag y) :
      Itinerary M x y (fun i => pdist ((M i).home (A.tag x)) x y)
  | hop {x y : X} (e : L) (h : A.path x y (.single e)) :
      Itinerary M x y (fun i => (M i).hop e x y)
  | join {x y z : X} {a b : I → ℝ} (p : Itinerary M x y a) (q : Itinerary M y z b) :
      Itinerary M x z (fun i => a i + b i)

namespace Itinerary

variable {M : I → LocalMetric A} {x y z : X} {a : I → ℝ}

theorem reverse (h : Itinerary M x y a) : Itinerary M y x a := by
  induction h with
  | @stay x y h =>
    have he : (fun i => pdist ((M i).home (A.tag x)) x y) =
        (fun i => pdist ((M i).home (A.tag y)) y x) := by
      funext i
      rw [h,pdist_sym]
    rw [he]
    exact .stay h.symm
  | @hop x y e h =>
    have he : (fun i => (M i).hop e x y) =
        (fun i => (M i).hop (A.rev e) y x) := funext fun i => (M i).hop_rev e _ _
    rw [he]
    exact .hop _ ⟨(A.src_rev e).trans h.2,(A.dst_rev e).trans h.1⟩
  | @join x y z a b _ _ ih₁ ih₂ =>
    rw [show (fun i => a i + b i) = (fun i => b i + a i) from funext fun _ => add_comm _ _]
    exact ih₂.join ih₁

private theorem from_many {f l : L} {p : List L} (h : A.path y z (.many f p l))
    (ih : Itinerary M (A.gate (following p l)) z
      (fun i => (M i).chart.cost (A.gate (following p l)) z (suffix p l))) :
    Itinerary M y z (fun i => (M i).chart.cost y z (.many f p l)) := by
  have hp : A.path y (A.head f) (.single f) := ⟨h.1,(A.head_tag f).symm⟩
  have ht : A.tag (A.head f) = A.tag (A.gate (following p l)) :=
    (A.head_tag f).trans ((Atlas.suffix_valid h).1.trans (A.gate_tag _).symm)
  have he (i : I) := (M i).decompose y z f p l
  simp_rw [he,← A.head_tag f]
  exact ((hop f hp).join (.stay ht)).join ih

theorem of_path {q : Route L} (h : A.path y z q) :
    Itinerary M y z (fun i => (M i).chart.cost y z q) := by
  cases q with
  | stay => exact .stay h
  | single e => exact .hop e h
  | many f p l =>
    induction p generalizing y f with
    | nil =>
      apply from_many h
      exact .hop _ (Atlas.suffix_valid h).2
    | cons g p ih =>
      apply from_many h
      exact ih g (Atlas.suffix_valid h).2

/-- Prepending one itinerary to another route never increases any
coordinate cost. An immediate reversal is removed at the splice. -/
theorem normalize_before [DecidableEq L] (h : Itinerary M x y a)
    {q : Route L} (hq : A.path y z q) :
    ∃ p, A.path x z p ∧ ∀ i,
      (M i).chart.cost x z p ≤ a i + (M i).chart.cost y z q := by
  induction h generalizing q with
  | @stay x y h =>
    refine ⟨q,?_,fun i => (M i).same_le h hq⟩
    unfold Atlas.path
    rw [h]
    exact hq
  | hop e h => exact ⟨_,Atlas.prepend_valid h hq,fun i => (M i).prepend_le h hq⟩
  | join _ _ ih₁ ih₂ =>
    obtain ⟨p,hp,hb⟩ := ih₂ hq
    obtain ⟨s,hs,ha⟩ := ih₁ hp
    refine ⟨s,hs,?_⟩
    intro i
    rw [add_assoc]
    exact (ha i).trans (add_le_add_right (hb i) _)

theorem normalize [DecidableEq L] (h : Itinerary M x y a) :
    ∃ p, A.path x y p ∧ ∀ i, (M i).chart.cost x y p ≤ a i := by
  obtain ⟨p,hp,hc⟩ := h.normalize_before (show A.path y y .stay from rfl)
  refine ⟨p,hp,?_⟩
  intro i
  have hh : (M i).chart.cost y y .stay = 0 := pdist_zero _ _
  simpa only [hh,add_zero] using hc i

end Itinerary

/-- A direct finite replacement for the lift-space proof. A and M
carry only the link incidence, gate locations, and one-junction data.
The additional hypothesis is connectivity of the tag graph. -/
theorem chart_min_pseudometric [Fintype L] [DecidableEq L] [Fintype I] [Nonempty I]
    (M : I → LocalMetric A) (hc : ∀ x y, ∃ p, A.path x y p) :
    ∃ (Q : PseudoMetricSpace X) (best : X → X → Route L),
      (∀ x y, best x y ∈ Route.candidates L ∧ A.path x y (best x y) ∧
        pdist Q x y = commonMax (fun i => (M i).chart) x y (best x y) ∧
        ∀ i, (M i).chart.cost x y (best x y) ≤ pdist Q x y) ∧
      (∀ x y p, A.path x y p →
        pdist Q x y ≤ commonMax (fun i => (M i).chart) x y p) ∧
      ∀ x y a, Itinerary M x y a → ∀ t, (∀ i, a i ≤ t) → pdist Q x y ≤ t := by
  let C (i : I) := (M i).chart
  choose best hfinite hpath hmin using fun x y =>
    finite_common_min A.graph C x y (hc x y)
  let d (x y : X) := commonMax C x y (best x y)
  let a (x y : X) (i : I) := (M i).chart.cost x y (best x y)
  have ha (x y : X) (i : I) : a x y i ≤ d x y := cost_le_commonMax C x y _ i
  have trip (x y : X) : Itinerary M x y (a x y) := Itinerary.of_path (hpath x y)
  have bound (x y : X) (b : I → ℝ) (h : Itinerary M x y b) (t : ℝ)
      (ht : ∀ i, b i ≤ t) : d x y ≤ t := by
    obtain ⟨p,hp,hcost⟩ := h.normalize
    exact (hmin x y p hp).trans (commonMax_le fun i => (hcost i).trans (ht i))
  have sym (x y : X) : d y x ≤ d x y :=
    bound _ _ _ (trip x y).reverse _ (ha x y)
  have tri (x y z : X) : d x z ≤ d x y + d y z :=
    bound _ _ _ ((trip x y).join (trip y z)) _ fun i => add_le_add (ha x y i) (ha y z i)
  have hz (x : X) : d x x = 0 := by
    have hu := bound x x _ (.stay rfl) 0 (fun _ => (pdist_zero _ _).le)
    linarith [tri x x x]
  let Q : PseudoMetricSpace X :=
    { dist := d, dist_self := hz, dist_comm := fun x y => le_antisymm (sym y x) (sym x y)
      dist_triangle := tri }
  exact ⟨Q,best,fun x y => ⟨hfinite x y,hpath x y,rfl,ha x y⟩,hmin,bound⟩

end KiwiLean.R412
