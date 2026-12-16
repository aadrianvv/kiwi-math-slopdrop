import KiwiLean.R412.GatePrice
import KiwiLean.R412.RoadTable

/-!
# R412: the stay and hop charges for a large score gap

Use the tested leg itself, even if a different chart minimizes
the quotient. For a hop the two side blocks are charged to the
corresponding endpoints; for a stay use the common gate as the
comparison point for each remaining coordinate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)

def RawGap (e : E) (x y : X) :=
  R.aux x ∨ R.aux y ∨ 10000*R.D ≤ |(R.ruler e).ρ (R.plan.project e x) - (R.ruler e).ρ (R.plan.project e y)|

namespace Trial

variable {R} (T : R.Trial) (H : R.LocalTests) {l : L} {e : E} {x y : X}
  {p : Route L} {r : ℝ}

include H

theorem price_test (hp : p ∈ R.atlas.choices x y)
    (ht : R.plan.leg e x y ∈ R.plan.word x y p) (h : R.RawGap e x y)
    (hr : 0 ≤ r) (hu : R.plan.Quiet T.Bscore x y p r) : pdist T.D x y ≤ r := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
  have hh : R.sheet.tested R.aux x y p := by
    rcases h with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    refine .inr (.inr ⟨i,?_⟩)
    let t := (R.plan.word x y p).get i
    change 10000*R.D ≤ |(R.ruler t.1).ρ t.2.1 - (R.ruler t.1).ρ t.2.2|
    unfold t
    rw [hi]
    exact h
  exact (T.eight H hp hh).trans
    (peak_le hr (fun j _ => T.quiet_iff.mp hu j))

theorem stay_price (hl : R.atlas.graph.src l = R.atlas.tag x)
    (ht : R.atlas.tag x = R.atlas.tag y) (h : R.RawGap (R.plan.long l) x y) :
    pdist T.D x y ≤ T.price l x + T.price l y +
      |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) y| := by
  have hm : R.plan.leg (R.plan.long l) x y ∈ R.plan.word x y .stay :=
    R.plan.mem_block.mpr ⟨.inr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩,rfl,rfl⟩
  have hn := add_nonneg (T.price_nn l x) (T.price_nn l y)
  apply T.price_test H (local_choice (o := none) ht) hm h (add_nonneg hn (abs_nonneg _))
  intro t ht'
  obtain ⟨he,hx,hy⟩ := R.plan.mem_block.mp ht'
  rw [hx,hy,T.projected_score H,T.projected_score H]
  by_cases hu : t.1 = R.plan.long l
  · rw [hu]
    exact le_add_of_nonneg_left hn
  have hv : R.plan.incident y t.1 := by rw [StarPlan.incident,← ht]; exact he
  refine (abs_sub_le _ (T.Bscore t.1 (R.atlas.gate l)) _).trans ?_
  rw [abs_sub_comm _ (T.Bscore t.1 y)]
  exact (add_le_add (T.price_ge he hu) (T.price_ge hv hu)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem hop_price (hp : R.atlas.path x y (.single l)) (h : R.RawGap (R.plan.long l) x y) :
    pdist T.D x y ≤ T.price l x + T.price (R.atlas.rev l) y +
      |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) y| := by
  have hm : R.plan.leg (R.plan.long l) x y ∈ R.plan.word x y (.single l) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have h₁ := T.price_nn l x
  have h₂ := T.price_nn (R.atlas.rev l) y
  apply T.price_test H (local_choice (o := some l) hp) hm h (by positivity)
  intro t ht
  change t ∈ R.plan.side l x (R.atlas.gate l) ++ [R.plan.leg (R.plan.long l) x y] ++
    R.plan.side (R.atlas.rev l) (R.atlas.head l) y at ht
  rcases List.mem_append.mp ht with hh|hh
  · rcases List.mem_append.mp hh with hh|hh
    · exact (T.side_price H hp.1 (.inl hh)).trans (by linarith [abs_nonneg (T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) y)])
    obtain rfl := List.mem_singleton.mp hh
    simp only [StarPlan.leg,T.projected_score H]
    exact le_add_of_nonneg_left (add_nonneg h₁ h₂)
  exact (T.side_price H ((R.atlas.src_rev _).trans hp.2) (.inr hh)).trans
    (by linarith [abs_nonneg (T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) y)])

end Trial
end KiwiLean.R412.Routing.Scheme

end

/-!
# R412: the static axis checks used for inverse locality

Record the direct and reverse orientations of every long edge.
The far collar is the much weaker threshold needed from (3).
The panel at a tag lists all its incident names; nonauxiliary
points retain their coarse projection in every common channel.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  (C : R.Catalogue) [DecidableEq L]

structure Catalogue.Axes where
  reverse : L → Bool
  flip : ∀ l, reverse (R.atlas.rev l) = !reverse l
  distinct : ∀ l, R.atlas.graph.src l ≠ R.atlas.graph.dst l
  ends : ∀ l, let a := R.ruler (R.plan.long l)
    R.atlas.gate l = if reverse l then a.right else a.left
  far : ∀ x l, R.atlas.graph.src l = R.atlas.tag x → R.remote (R.atlas.rev l) x
  short : ∀ c e, e ∈ R.plan.short c → (R.ruler e).ρ (R.ruler e).right ≤ R.D
  direct : ∀ x e, ¬R.aux x → R.plan.incident x e → (R.ruler e).ρ (R.plan.project e x) = (R.ruler e).ρ x
  complete : ∀ c x, R.atlas.tag x = c → ∀ e, R.plan.incident x e →
    ∃ f, (C.panel c).S.name f = e
  orientation : ∀ c l, R.atlas.graph.src l = c → ∀ f, (C.panel c).S.name f = R.plan.long l →
    (C.panel c).S.reverse f = reverse l

variable {C} (A : C.Axes) {l : L} {e : E} {x y : X}

namespace Catalogue.Axes

omit [DecidableEq L] in
include A in
theorem gate_ends (l : L) : R.gateEnds l := by
  have hh := A.ends l
  have hv := A.ends (R.atlas.rev l)
  dsimp only at hh hv
  rw [A.flip,R.plan.reverse] at hv
  cases h : A.reverse l <;>
    simp only [h,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at hh hv
  · exact .inl ⟨hh.symm,hv.symm⟩
  exact .inr ⟨hh.symm,hv.symm⟩

omit [DecidableEq L] in
theorem outward {l : L} (h : R.atlas.graph.src l = R.atlas.tag x) :
    R.plan.incident x (R.plan.long l) :=
  .inr ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [DecidableEq L] [Fintype L] in
theorem either_tag (h : R.atlas.tag x = R.atlas.graph.src l ∨
    R.atlas.tag x = R.atlas.graph.dst l) :
    ∃ k, R.atlas.graph.src k = R.atlas.tag x ∧ R.plan.long k = R.plan.long l := by
  rcases h with h|h
  · exact ⟨l,h.symm,rfl⟩
  exact ⟨_,(R.atlas.src_rev _).trans h.symm,R.plan.reverse l⟩

end Catalogue.Axes

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] (H : R.LocalTests)

include H

theorem LocalTests.common_name (h : R.atlas.path x y (.single l)) (hn : R.atlas.tag x ≠ R.atlas.tag y)
    (hx : x ∈ R.support e) (hy : y ∈ R.support e) : e = R.plan.long l := by
  rcases H.situated e with ⟨k,hk,_,_,hs⟩|⟨c,_,hs⟩
  · rcases hs x hx with hx|hx <;> rcases hs y hy with hy|hy
    · exact (hn (hx.trans hy.symm)).elim
    · rw [R.atlas.simple l k (h.1.trans hx) (h.2.trans hy)]
      exact hk.symm
    · have he := R.atlas.simple (R.atlas.rev l) k
        ((R.atlas.src_rev _).trans (h.2.trans hy)) ((R.atlas.dst_rev _).trans (h.1.trans hx))
      rw [← he,R.plan.reverse] at hk
      exact hk.symm
    · exact (hn (hx.trans hy.symm)).elim
  exact (hn ((hs x hx).trans (hs y hy).symm)).elim

theorem LocalTests.foreign_forbidden (h : R.atlas.path x y (.single l)) (hn : R.atlas.tag x ≠ R.atlas.tag y)
    (hx : R.plan.incident x e) (he : e ≠ R.plan.long l) : y ∈ R.forbidden e :=
  R.mem_forbidden.mpr (.inr (.inl (fun hy => he
    (H.common_name h hn (H.incidence.covers _ _ hx) hy))))

end KiwiLean.R412.Routing.Scheme

end

/-!
# R412: the one-sided outward inequality at a truncated long edge

The far side of the incident long edge is empty in this panel.
Subtract the competing near-side maximum before clipping. Unless
clipped at zero the result pays for the entire near-side price,
losing only the perturbation budget along a single leaf path.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V F K : Type*} [Fintype F] [Fintype K] (Q : SplitTree V F)
  {e : F} {o : V} {s : F → ℝ} {leaf : K → V} {p : V → ℝ} {M k P : ℝ}

theorem projected_price (ho : ∀ f, Q.side f o = false) (hl : Q.spans leaf)
    (hk : (Fintype.card F:ℝ) ≤ k) (hm : 0 ≤ M)
    (he : ∀ f, f ≠ e → Q.inSide e false f)
    (h : Q.carries e false s M P) (hp : Q.point o leaf s p)
    (hx : 0 < Q.project e p) :
    Q.project e p ≤ s e - P + k*M := by
  obtain ⟨w,hw⟩ := Q.raw_exists hl s e
  have hh := Q.project_raw ho hp hw
  obtain ⟨X,Y,hX,hY,rfl⟩ := hw
  have hz : Q.suppressed e true s := by
    intro f hf
    have hu := hf.1
    by_cases hne : f = e
    · rw [hne,Q.start] at hu
      contradiction
    rw [(he f hne).1] at hu
    contradiction
  rw [clip,Q.side_zero hz hY,add_zero] at hh
  have hu : Q.project e p ≤ s e - X := by
    rw [hh] at hx ⊢
    have hmin := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
    rw [max_eq_right hmin.le]
    exact min_le_right _ _
  linarith [Q.side_lower hl hk hm h hX]

end KiwiLean.R412.SplitTree

end

/-!
# R412: the competing near-side price in an actual panel

Each other incident edge lies on the near side of the outgoing cut.
Read its directed score from the gate. If the opposite point forbids
the corresponding channel, the loss from the nominal value is at
most the noise budget for this pair. No assumption on which leaf
pair or projecting edge wins is used.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c) (T : R.Trial) (H : R.LocalTests)
  (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
  {l : L} {x y : X}

namespace Panel

theorem leaf_side {e f : P.F} (hl : R.atlas.graph.src l = c)
    (he : P.S.name e = R.plan.long l) (hf : f ≠ e) :
    (P.tree T H).inSide e false f := by
  have hn : P.S.name f ≠ R.plan.long l := fun h =>
    hf (P.S.name.injective (h.trans he.symm))
  obtain ⟨g,hg,_,hu,_⟩ := P.S.exits l hl f hn
  obtain rfl := P.S.name.injective (hg.trans he.symm)
  exact hu _ hf

theorem price_member {e f : P.F} (hl : R.atlas.graph.src l = c)
    (he : P.S.name e = R.plan.long l) (hf : f ≠ e)
    (hy : y ∈ R.forbidden (P.S.name f)) (x : X) :
    R.amp*|T.Bscore (P.S.name f) x - T.Bscore (P.S.name f) (R.atlas.gate l)| -
      R.lip*pdist T.D x y ≤
    (P.tree T H).directed (P.values T H W σ x) ((P.tree T H).u e) f := by
  let Q := P.tree T H
  let M := P.margins T H
  have hn : P.S.name f ≠ R.plan.long l := fun h =>
    hf (P.S.name.injective (h.trans he.symm))
  obtain ⟨g,hg,hp⟩ := (P.S.gates T H R.amp M (Trial.positive_amp H)).endTest l hl f hn
  obtain rfl := P.S.name.injective (hg.trans he.symm)
  have hh := hp.rise (T.amp_pos W).le f x
  change |Q.directed ((P.fields T H W).initial x) (Q.u g) f| =
    R.amp*|T.Bscore (P.S.name f) x - T.Bscore (P.S.name f) (R.atlas.gate l)| at hh
  have hn := (P.fields T H W).score_lipschitz (W.overlap _) x y σ f
  have hf' : y ∈ (P.fields T H W).forbidden f := hy
  erw [(P.fields T H W).forbidden_zero hf' σ,sub_self,sub_zero] at hn
  change |P.values T H W σ x f - (P.fields T H W).initial x f| ≤ R.lip*pdist T.D x y at hn
  have h₀ : 0 ≤ Q.directed ((P.fields T H W).initial x) (Q.u g) f := by
    obtain ⟨h₁,h₂⟩ := P.S.nominal T H M W f x
    unfold SplitTree.directed
    split
    · exact sub_nonneg.mpr (h₂.trans (le_add_of_nonneg_right (M.right_nn f)))
    exact (M.left_nn f).trans h₁
  rw [← hh,abs_of_nonneg h₀]
  change _ ≤ Q.directed (P.values T H W σ x) (Q.u g) f
  unfold SplitTree.directed
  split <;> linarith [abs_le.mp hn]

theorem carries_price {e : P.F} (ht : R.atlas.tag x = c)
    (hl : R.atlas.graph.src l = c) (he : P.S.name e = R.plan.long l)
    (ha : ∀ f, R.plan.incident x f → ∃ g, P.S.name g = f)
    (hy : ∀ f, R.plan.incident x f → f ≠ R.plan.long l → y ∈ R.forbidden f) :
    (P.tree T H).carries e false (P.values T H W σ x) (R.lip*pdist T.D x y)
      (R.amp*T.price l x) := by
  constructor
  · intro f hf
    have hn : f ≠ e := by
      intro h
      have hh := hf.2
      rw [h,(P.tree T H).finish] at hh
      contradiction
    have hne : P.S.name f ≠ R.plan.long l := fun h =>
      hn (P.S.name.injective (h.trans he.symm))
    have h := P.price_member T H W σ hl he hn (hy _ (P.S.active x ht f) hne) x
    apply le_trans _ h
    linarith [mul_nonneg (T.amp_pos W).le (abs_nonneg (T.Bscore (P.S.name f) x -
      T.Bscore (P.S.name f) (R.atlas.gate l)))]
  rcases T.price_case l x with hp|⟨f,hf,hn,hp⟩
  · exact .inl (by rw [hp,mul_zero])
  obtain ⟨g,rfl⟩ := ha f hf
  have hne : g ≠ e := fun h => hn (h ▸ he)
  exact .inr ⟨g,P.leaf_side T H hl he hne,
    le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hp (T.amp_pos W).le) le_rfl)
      (P.price_member T H W σ hl he hne (hy _ hf hn) x)⟩

end Panel
end KiwiLean.R412.Routing.Scheme

end

/-!
# R412: the untruncated part of (9) in the native orientation

Measure the location and score from the nominal near endpoint,
not the extended endpoint used by reconstruction. The shift cancels
exactly in this inequality even on a doubly extended segment.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}

namespace Catalogue.Axes

def facing (l : L) (T : R.Trial) (t : ℝ) :=
  if A.reverse l then R.amp*T.length (R.plan.long l)-t else t

theorem facing_project {c : B} (H : R.LocalTests) (T : R.Trial)
    (hl : R.atlas.graph.src l = c) {e : (C.panel c).F}
    (he : (C.panel c).S.name e = R.plan.long l) (t : ℝ) :
    A.facing l T (((C.panel c).oriented T H).toBase e t) =
      t - ((C.panel c).margins T H).left e := by
  let P := C.panel c
  change A.facing l T ((if P.S.reverse e then (-1:ℝ) else 1) *
    (t - ((P.margins T H).left e + if P.S.reverse e then R.amp*T.length (P.S.name e) else 0))) = _
  unfold P facing
  rw [A.orientation c l hl e he,he]
  split <;> ring

theorem outgoing_price (hl : R.atlas.graph.src l = R.atlas.tag x)
    (hy : ∀ f, R.plan.incident x f → f ≠ R.plan.long l → y ∈ R.forbidden f)
    (hx : 0 < A.facing l T (D.display (R.plan.long l) x)) :
    A.facing l T (D.display (R.plan.long l) x) ≤
      A.facing l T (T.baseScore W σ x (R.plan.long l)) - R.amp*T.price l x +
        R.b*(R.lip*pdist T.D x y) := by
  let c := (D.pick x).1
  let P := C.panel c
  let Q := P.tree T H
  let s := P.values T H W σ x
  let z := Q.onEdge (D.pick x).2.val.1 (D.t x)
  obtain ⟨e,he⟩ := A.complete c x (D.tag x) _ (outward hl)
  have hc := hl.trans (D.tag x)
  have hh : A.facing l T (D.display (R.plan.long l) x) =
      Q.project e z - (P.margins T H).left e := by
    change A.facing l T (P.display T H (D.pick x).2 (D.t x) _) = _
    rw [← he,P.display_eq]
    exact A.facing_project H T hc he _
  have hs : A.facing l T (T.baseScore W σ x (R.plan.long l)) =
      s e - (P.margins T H).left e := by
    have hu := A.facing_project H T hc he (T.sample W (P.oriented T H) x σ e)
    rw [T.reverse_sample] at hu
    change A.facing l T (T.baseScore W σ x (P.S.name e)) = _ at hu
    rw [show P.S.name e = _ from he] at hu
    exact hu
  rw [hh] at hx ⊢
  rw [hs]
  have hp : Q.point P.o P.leaf s z := ⟨_,_,D.valid x⟩
  have hm : 0 ≤ R.lip := by unfold lip; positivity
  have hb : (Fintype.card P.F:ℝ) ≤ R.b :=
    (Nat.cast_le.mpr P.edge_count).trans H.edge_count
  have hu := Q.projected_price P.root P.spans hb (mul_nonneg hm (pdist_nn T.D x y))
    (fun f hf => P.leaf_side T H hc he hf)
    (P.carries_price T H W σ (D.tag x) hc he (A.complete c x (D.tag x)) hy)
    hp (lt_of_le_of_lt ((P.margins T H).left_nn e) (sub_pos.mp hx))
  linarith

end Catalogue.Axes
end KiwiLean.R412.Routing.Scheme

end
