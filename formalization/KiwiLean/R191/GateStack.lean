import KiwiLean.R191.StackedFacet
import KiwiLean.R191.GatePerturbation

/-!
# R191 lower bounds: the actual gate observations stack a facet

Change from the old simplex frame to the frame replacing the rear
observation by the plus-tip point. The strict signs are consequences
of the chart estimates. Together with the minus-tip inclusion this
gives a deterministic gap for every face count.
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Finset
open scoped Classical

namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)} {q : GateChart K C}
    {b t : AffineBasis (Option (Fin d)) ℝ (Ambient d)} {S : Finset (Ambient d)}

private theorem sampleFrame (hg : SampleGeneralPosition S) (g : Option (Fin d) → Ambient d)
    (hi : Function.Injective g) (hs : ∀ i, g i ∈ S) :
    ∃ b : AffineBasis (Option (Fin d)) ℝ (Ambient d), ∀ i, b i = g i := by
  let T := univ.image g
  have ht : T ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hs i
  have hcard : Fintype.card (Option (Fin d)) = finrank ℝ (Ambient d)+1 := by
    rw [Fintype.card_option,Fintype.card_fin,finrank_euclideanSpace_fin]
  have hc : T.card = finrank ℝ (Ambient d)+1 := by
    rw [show T = univ.image g by rfl,card_image_of_injective _ hi,card_univ,hcard]
  let e : Option (Fin d) ↪ T := ⟨fun i => ⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,
    fun _ _ he => hi (congrArg Subtype.val he)⟩
  have ha : AffineIndependent ℝ g := (hg T ht hc).comp_embedding e
  exact ⟨⟨g,ha,ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩,fun _ => rfl⟩

private theorem changed_coordinates (he : ∀ i, t (some i) = b (some i)) (z : Ambient d) :
    b.coord none z = t.coord none z * b.coord none (t none) ∧
      ∀ i, b.coord (some i) z = t.coord none z * b.coord (some i) (t none) +
        t.coord (some i) z := by
  constructor
  · rw [chart_affine_expansion t,Fintype.sum_option]
    simp [he,b.coord_apply]
  · intro i
    rw [chart_affine_expansion t,Fintype.sum_option]
    simp [he,b.coord_apply]

/-- Passing from rear to tip preserves all the required signs. -/
private theorem tip_cone (he : ∀ i, t (some i) = b (some i))
    (hplus : b.coord none (t none) < 0 ∧
      ∀ i, -10 * b.coord none (t none) < b.coord (some i) (t none))
    {z : Ambient d} (hout : 0 < b.coord none z ∧
      ∀ i, -10 * b.coord none z ≤ b.coord (some i) z) :
    t.coord none z < 0 ∧ ∀ i, 0 < t.coord (some i) z := by
  obtain ⟨he0,he1⟩ := changed_coordinates he z
  have hn : t.coord none z < 0 := by
    by_contra! h
    exact hout.1.not_ge (he0.trans_le (mul_nonpos_of_nonneg_of_nonpos h hplus.1.le))
  refine ⟨hn,?_⟩
  intro i
  linarith [he1 i,hout.2 i,mul_lt_mul_of_neg_left (hplus.2 i) hn]

/-- Pointwise local face test, allowing arbitrary remaining sample
points outside the cap, not just points close to the sectional simplex. -/
theorem GateChart.stack_gap (hd : 2 ≤ d) {i : ℕ} (hi : i < d)
    (g : Option (Fin d) → Ambient d) (hinj : Function.Injective g)
    (hs : ∀ j, g j ∈ S) (hK : ∀ z ∈ S, z ∈ K)
    (hold : ∀ z ∈ S, z ∈ Set.range g ∨ z ∉ C)
    (hgate : ∀ j k, |q.q k (g j) - q.q k (q.p j)| ≤ gateRadius d)
    {x w : Ambient d} (hx : x ∈ C) (hw : w ∈ C)
    (hplus : ∀ k, |q.q k x - q.q k q.x| ≤ gateRadius d)
    (hminus : ∀ k, |q.q k w - q.q k q.y| ≤ gateRadius d)
    (hnew : x ∉ S) (hg : SampleGeneralPosition (insert x S)) :
    hullFaceCount i (insert w (↑S : Set (Ambient d))) + 1 ≤
      hullFaceCount i (insert x (↑S : Set (Ambient d))) := by
  obtain ⟨b,hb⟩ := sampleFrame hg g hinj (fun j => mem_insert_of_mem (hs j))
  have hclose : q.Close b := by
    intro j k
    rw [hb]
    exact hgate j k
  have hsub : univ.image g ⊆ S := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact hs j
  have hcard : d+1 ≤ S.card := by
    have hc := card_le_card hsub
    rwa [card_image_of_injective _ hinj,card_univ,Fintype.card_option,Fintype.card_fin] at hc
  have hminus' : w ∈ convexHull ℝ (↑S : Set (Ambient d)) := by
    have hbs : Set.range b ⊆ (↑S : Set (Ambient d)) := Set.range_subset_iff.mpr fun j => by
      rw [hb]
      exact hs j
    exact convexHull_mono hbs (hclose.minus_mem hw hminus)
  let f (j : Option (Fin d)) := j.elim x (fun k => g (some k))
  have hfi : Function.Injective f := by
    rintro (_|j) (_|k) he
    · rfl
    · change x = g (some k) at he
      exact (hnew (he.symm ▸ hs (some k))).elim
    · change g (some j) = x at he
      exact (hnew (he ▸ hs (some j))).elim
    · exact hinj he
  have hfs : ∀ j, f j ∈ insert x S := by
    rintro (_|j)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hs (some j))
  obtain ⟨t,ht⟩ := sampleFrame hg f hfi hfs
  have ht0 : t none = x := ht none
  have ht1 (j : Fin d) : t (some j) = g (some j) := ht (some j)
  have he (j : Fin d) : t (some j) = b (some j) := (ht1 j).trans (hb _).symm
  have hplus' := hclose.plus_out hx hplus
  rw [← ht0] at hplus'
  have hstack : Stacks t S := by
    constructor
    · intro z hz
      obtain ⟨j,rfl⟩ := mem_stackBase.mp hz
      rw [ht1]
      exact hs _
    · intro z hz hn
      apply tip_cone he hplus'
      rcases hold z hz with ⟨j,rfl⟩ | ho
      · cases j with
        | none =>
          rw [← hb none,b.coord_apply_eq]
          exact ⟨zero_lt_one,fun j => by rw [b.coord_apply_ne (by simp)]; norm_num⟩
        | some j => exact (hn (mem_stackBase.mpr ⟨j,ht1 j⟩)).elim
      · exact hclose.outside_cone (hK z hz) ho
  rw [← ht0] at hg ⊢
  refine hstack.hullFaceCount_gap ?_ hcard hd hi hminus'
  convert hg using 1
  congr 2
  exact Subsingleton.elim _ _

end KiwiLean.R191
