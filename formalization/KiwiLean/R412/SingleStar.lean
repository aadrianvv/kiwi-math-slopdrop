import KiwiLean.R412.StarCarrier

/-!
# R412: the one-edge-per-base-label calculation in a common ball

With one tag, the short edges and outgoing links give disjoint
sets of supported directions. With two tags, all but the crossing
link vanish by the gate ties. Both calculations apply at once to
every input pseudometric respecting the declared zero pairs.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive StarData

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] {N : ℕ}
  {S : Sheet X I B L E N} (V : StarPlan S.atlas E)

structure Incidence : Prop where
  subs : V.Substitutes
  covers : ∀ x e, V.incident x e → x ∈ S.support e
  fresh : ∀ c, ∀ l ∈ outgoing S.atlas c, V.long l ∉ V.short c
  injective : ∀ c, Set.InjOn V.long ↑(outgoing S.atlas c)

def pinned (l : L) (x : X) :=
  ∀ e, V.incident (S.atlas.gate l) e → e ≠ V.long l →
    x = S.atlas.gate l ∨ (S.ruler e).tied x (S.atlas.gate l)

def together (x z : X) :=
  S.atlas.tag x = S.atlas.tag z ∨
    ∃ l, S.atlas.path x z (.single l) ∧ V.pinned l x ∧ V.pinned (S.atlas.rev l) z

def directions (c : B) : Finset E := V.short c ∪ (outgoing S.atlas c).image V.long

variable {V} {g : E → PseudoMetricSpace X}

omit [DecidableEq L] in
theorem mem_directions (V : StarPlan S.atlas E) (x : X) (e : E) :
    e ∈ V.directions (S.atlas.tag x) ↔ V.incident x e := by
  simp only [directions,mem_union,mem_image,incident]

theorem Incidence.stay (H : V.Incidence) (hg : S.Tied g) (x z : X) :
    (V.parts x z .stay).cost g =
      ∑ e ∈ V.directions (S.atlas.tag x), pdist (g e) x z := by
  let c := S.atlas.tag x
  have hd : Disjoint (V.short c) ((outgoing S.atlas c).image V.long) := by
    refine disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hf
    exact H.fresh c l hl he
  have hu := V.block_cost g zero_lt_one c (outgoing S.atlas c) x z
  rw [div_one,StarData.partial_dist] at hu
  rw [parts,ChartWord.parts_cost,word,staying,← hu,directions,sum_union hd,
    sum_image (H.injective c)]
  change (∑ e ∈ V.short c, pdist (g e) (V.project e x) (V.project e z)/1) +
    (∑ l ∈ outgoing S.atlas c,
      pdist (g (V.long l)) (V.project (V.long l) x) (V.project (V.long l) z)/1) = _
  simp only [H.subs.compare hg,div_one]

theorem Incidence.fixed (H : V.Incidence) (hg : S.Tied g) {x : X} {l : L}
    (hp : V.pinned l x) : (V.array g zero_lt_one).tail l x = 0 := by
  let c := S.atlas.graph.src l
  have hl : l ∈ outgoing S.atlas c := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hf (e : E) (he : e ∈ V.short c ∨ ∃ f ∈ outgoing S.atlas c, V.long f = e)
      (hne : e ≠ V.long l) : pdist (V.coordinate g zero_lt_one e) x (S.atlas.gate l) = 0 := by
    change pdist (g e) _ _/1 = 0
    rw [H.subs.compare hg,div_one]
    rcases hp e (by rw [incident,S.atlas.gate_tag]; exact he) hne with hx|hx
    · rw [hx,pdist_zero]
    · exact hg _ _ _ hx
  unfold StarData.tail StarData.other
  rw [partial_dist]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0:ℝ))
  · exact sum_eq_zero fun e he =>
      hf e (.inl he) (fun h => H.fresh c l hl (h ▸ he))
  · refine sum_eq_zero ?_
    intro f h
    obtain ⟨hne,hf'⟩ := mem_erase.mp h
    exact hf _ (.inr ⟨f,hf',rfl⟩) (fun hfl => hne (H.injective c hf' hl hfl))

theorem Incidence.cross (H : V.Incidence) (hg : S.Tied g) {x z : X} {l : L}
    (hx : V.pinned l x) (hz : V.pinned (S.atlas.rev l) z) :
    (V.parts x z (.single l)).cost g = pdist (g (V.long l)) x z := by
  have hu := V.hop_cost g zero_lt_one l x z
  rw [div_one,StarData.hop,H.fixed hg hx,H.fixed hg hz,zero_add,add_zero] at hu
  rw [parts,ChartWord.parts_cost,word,← hu]
  change pdist (g (V.long l)) _ _/1 = _
  rw [H.subs.compare hg,div_one]

theorem Incidence.common (H : V.Incidence) {x z : X} (h : V.together x z) :
    ∃ p ∈ S.atlas.choices x z, ∃ U : Finset E,
      (∀ e ∈ U, x ∈ S.support e ∧ z ∈ S.support e) ∧
      ∀ g, S.Tied g → (V.parts x z p).cost g = ∑ e ∈ U, pdist (g e) x z := by
  rcases h with he|⟨l,hp,hx,hz⟩
  · refine ⟨.stay,local_choice (o := none) he,V.directions (S.atlas.tag x),?_,
      fun _ hg => H.stay hg x z⟩
    intro e hu
    exact ⟨H.covers _ _ ((V.mem_directions x e).mp hu),
      H.covers _ _ ((V.mem_directions z e).mp (he ▸ hu))⟩
  · refine ⟨.single l,local_choice (o := some l) hp,{V.long l},?_,fun g hg => ?_⟩
    · intro e he
      obtain rfl := mem_singleton.mp he
      exact ⟨H.covers x _ (.inr ⟨l,mem_filter.mpr ⟨mem_univ _,hp.1⟩,rfl⟩),
        H.covers z _ (.inr ⟨S.atlas.rev l,mem_filter.mpr ⟨mem_univ _,
          (S.atlas.src_rev l).trans hp.2⟩,V.reverse l⟩)⟩
    · rw [sum_singleton]
      exact H.cross hg hx hz

end KiwiLean.R412.StarPlan
