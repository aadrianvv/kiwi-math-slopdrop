import KiwiLean.R412.SearchChartNames

/-! Relabeling can change `Finset.toList` order. The correct comparison
of the geometric and printed chart descriptors is permutation of the
*full list of labeled projected legs*, including repetitions. This both
preserves chart costs and is stronger than equating numerical lengths. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
noncomputable section
namespace KiwiLean.R412.StarPlan
variable {X B C E L K : Type*} {A : Atlas X B L} {T : Atlas X C K}
  {P : StarPlan A E} {Q : StarPlan T E} {i : C ≃ B} {j : L ≃ K}

structure Related (P : StarPlan A E) (Q : StarPlan T E) (i : C ≃ B) (j : L ≃ K) : Prop where
  src : ∀ l, A.graph.src l=i (T.graph.src (j l))
  dst : ∀ l, A.graph.dst l=i (T.graph.dst (j l))
  tag : ∀ x, A.tag x=i (T.tag x)
  gate : ∀ l, A.gate l=T.gate (j l)
  rev : ∀ l, j (A.rev l)=T.rev (j l)
  long : ∀ l, P.long l=Q.long (j l)
  short : ∀ c, P.short (i c)=Q.short c
  project : ∀ e x, P.project e x=Q.project e x

namespace Related
variable (H : Related P Q i j)
include H

theorem leg (e : E) (x y : X) : P.leg e x y=Q.leg e x y := by
  simp only [StarPlan.leg,H.project]

theorem shortWord (c : C) (x y : X) : P.shortWord (i c) x y=Q.shortWord c x y := by
  simp only [StarPlan.shortWord,H.short,H.leg]

omit H in
private theorem mappedList (j : L ≃ K) (s : Finset L) (t : Finset K)
    (hs : ∀ l, l ∈ s ↔ j l ∈ t) : (s.toList.map j).Perm t.toList := by
  apply (List.perm_ext_iff_of_nodup (List.Nodup.map j.injective (nodup_toList _)) (nodup_toList _)).mpr
  intro k
  obtain ⟨l,rfl⟩ := j.surjective k
  simp only [List.mem_map,mem_toList,j.injective.eq_iff,exists_eq_right]
  exact hs l

theorem block (c : C) (s : Finset L) (t : Finset K) (hs : ∀ l, l ∈ s ↔ j l ∈ t) (x y : X) :
    (P.block (i c) s x y).Perm (Q.block c t x y) := by
  let f := fun l : K => Q.leg (Q.long l) x y
  have h := (mappedList j s t hs).map f
  simp only [List.map_map,Function.comp_def] at h
  simp only [StarPlan.block,H.shortWord,H.leg,H.long]
  exact List.Perm.append_left _ h

variable [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
omit [DecidableEq L] [DecidableEq K] in
theorem outgoing (c : C) (l : L) :
    l ∈ StarData.outgoing A (i c) ↔ j l ∈ StarData.outgoing T c := by
  simp only [StarData.outgoing,mem_filter,mem_univ,true_and,H.src,i.injective.eq_iff]

theorem side (l : L) (x y : X) : (P.side l x y).Perm (Q.side (j l) x y) := by
  unfold StarPlan.side
  rw [H.src]
  apply H.block
  intro k
  simp only [mem_erase,ne_eq,j.injective.eq_iff,H.outgoing]

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem head (l : L) : A.head l=T.head (j l) := by
  simp only [Atlas.head,H.gate,H.rev]

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem middle (l : L) (v : List L) (m : L) :
    P.middle l v m=Q.middle (j l) (v.map j) (j m) := by
  have turn (l m : L) : P.turn l m=Q.turn (j l) (j m) := by
    simp only [StarPlan.turn,H.dst,H.gate,H.head,H.shortWord]
  induction v generalizing l with
  | nil => exact turn _ _
  | cons a t ih => simp only [List.map_cons,StarPlan.middle,turn,H.long,H.gate,H.head,H.leg,ih]

theorem words (x y : X) (p : Route L) : (P.word x y p).Perm (Q.word x y (Route.rename j p)) := by
  cases p with
  | stay =>
    unfold Route.rename StarPlan.word StarPlan.staying
    rw [H.tag]; exact H.block _ _ _ (H.outgoing _) x y
  | single l =>
    simp only [Route.rename,StarPlan.word,StarPlan.hop,H.gate,H.leg,H.long,H.head]
    apply List.Perm.append
    · exact (H.side l _ _).append_right _
    simpa only [H.rev] using H.side (A.rev l) _ _
  | many l v m =>
    simp only [Route.rename,StarPlan.word,StarPlan.start,StarPlan.stop,H.middle,H.gate,H.long,H.leg,H.head]
    apply List.Perm.append
    · exact ((H.side l _ _).append_right _).append_right _
    apply List.Perm.append_left
    simpa only [H.rev] using H.side (A.rev m) _ _

theorem cost (g : E → PseudoMetricSpace X) (x y : X) (p : Route L) :
    (P.parts x y p).cost g=(Q.parts x y (Route.rename j p)).cost g := by
  rw [StarPlan.parts,StarPlan.parts,ChartWord.parts_cost,ChartWord.parts_cost]
  exact ((H.words x y p).map _).sum_eq
end Related
end KiwiLean.R412.StarPlan

namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)
  (tag : P.shape.Points (X := X) → P.shape.Palette) (ht : ∀ z, tag z=P.targetTag z)

theorem chart_plan (Q : P.run.oriented.Grounded) :
    StarPlan.Related (P.shape.makePlan tag (P.checks_exact ht)) Q.plan P.colourEquiv P.rayEquiv := by
  refine ⟨P.raw_src,P.raw_dst,ht,P.raw_gate,fun _ => rfl,fun _ => rfl,?_,P.project_exact⟩
  intro c
  ext e
  change (e ∈ univ.filter (fun k => P.shape.rawLong k=false ∧ P.shape.active (P.colourName c) k)) ↔ _
  rw [mem_filter,Q.short_iff]
  have he := P.long_exact e
  have hf : P.shape.rawLong e=false ↔ e ∈ Incisions.intact P.short := by
    cases h : P.shape.rawLong e <;> simp [h] at he ⊢ <;> tauto
  simp only [mem_univ,true_and,hf,P.active_exact]

theorem printed_chart_cost (Q : P.run.oriented.Grounded) (g : P.shape.Cells → PseudoMetricSpace (P.shape.Points (X := X)))
    (x y : P.shape.Points (X := X)) (p : Route P.shape.RawRays) :
    ((P.shape.makePlan tag (P.checks_exact ht)).parts x y p).cost g =
      (Q.plan.parts x y (Route.rename P.rayEquiv p)).cost g :=
  (P.chart_plan tag ht Q).cost g x y p

#print axioms printed_chart_cost
end KiwiLean.R412.Routing.Diagram.Search.Physical
