import KiwiLean.Wave3_7Realization

/-! Duplicate a finite signed request list and perform the two copies on
reflected charts of one rational polytope. The symmetry center is integral
and can be translated to the origin without affecting lattice counts. -/
namespace KiwiLean.Wave3_7
open Finset Set Polynomial
noncomputable section

def duplicateSlot {α : Type*} (xs : List α) :
    Bool × Fin xs.length ≃ Fin (xs++xs).length :=
  (Equiv.boolProdEquivSum (Fin xs.length)).trans
    (finSumFinEquiv.trans (finCongr (List.length_append ..).symm))

theorem duplicateSlot_get {α : Type*} (xs : List α) (b : Bool) (i : Fin xs.length) :
    (xs++xs).get (duplicateSlot xs (b,i)) = xs.get i := by
  cases b
  · change (xs++xs)[i.val] = xs[i.val]
    rw [List.getElem_append_left i.isLt]
  · change (xs++xs)[xs.length+i.val] = xs[i.val]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

private def duplicateSites {α β : Type*} (xs : List α) (ys : List β) :
    Bool × (Fin xs.length ⊕ Fin ys.length) ≃ Fin (xs++xs).length ⊕ Fin (ys++ys).length :=
  (Equiv.prodSumDistrib ..).trans ((duplicateSlot xs).sumCongr (duplicateSlot ys))

/-- The actual cap-and-cut construction has a centrally symmetric version:
the requests are literally duplicated in disjoint reflected neighborhoods. -/
theorem realize_doubled_requests (d : ℕ) (grafts : List (GraftRequest (HostAxis d)))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hm : ∀ a ∈ cuts, 0 < a) :
    ∃ (K : Set (HostAxis d → ℝ)) (B : ℚ[X]) (v : HostAxis d → ℤ)
      (trace : RequestTrace (grafts++grafts) (cuts++cuts) p K),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∃ w : HostAxis d → ℤ, v = 2 • w) ∧ centralReflect v '' K = K ∧
      (∀ i : Fin (grafts++grafts).length,
        let D := ((grafts++grafts).get i).2
        let O := {x | chartHeight (trace.chart (.inl i)) D.height x <
          chartLevel (trace.chart (.inl i)) (trace.apex (.inl i)) D.height D.baseHeight}
        K ∩ O = ((trace.chart (.inl i)).place (trace.apex (.inl i)) ''
          graftCap D.height D.freeRegion D.baseHeight) ∩ O) ∧
      (∀ i : Fin (cuts++cuts).length, IsExposed ℝ K
        ((trace.chart (.inr i)).place (trace.apex (.inr i)) ''
          graftSection (cutHeightOn (HostAxis d) p) (closedOrthant (HostAxis d)) ((cuts++cuts).get i))) ∧
      ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        2*((grafts.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum -
          (cuts.map fun m ↦ (Nat.card (StrictCut (Fintype.card (HostAxis d)) p (m*k)):ℚ)).sum) := by
  classical
  let I := Fin grafts.length ⊕ Fin cuts.length
  let N := Fintype.card I
  let idx := Fintype.equivFin I
  let size : I → ℕ := Sum.elim (fun i ↦ (grafts.get i).2.neighborhood_subset_box.choose) cuts.get
  let b := ∑ s : I, size s
  let T := 2*(b+1)
  let site (s : I) := (idx s).val+1
  let L (s : I) := lowerChainChart d (site s)
  let t (s : I) := lowerChainApex d T (site s)
  let P := lowerChainHost d N T
  let v := tallMirror d N T
  let H := hullWithReflection v P
  let e := duplicateSites grafts cuts
  let chart z := if (e.symm z).1 then (L (e.symm z).2).opposite else L (e.symm z).2
  let apex z := if (e.symm z).1 then v - t (e.symm z).2 else t (e.symm z).2
  let N₀ := requestedNeighborhood grafts cuts p L t
  let NN := requestedNeighborhood (grafts++grafts) (cuts++cuts) p chart apex
  have far : 2*b<T := by dsimp [T]; omega
  have small (s : I) : size s ≤ b := single_le_sum (fun i _ ↦ Nat.zero_le (size i)) (mem_univ s)
  have incl (s : I) : N₀ s ⊆ lowerChainNeighborhood d T b (site s) := by
    cases s with
    | inl i =>
      apply Set.image_mono
      intro x hx a
      obtain ⟨hl,hu⟩ := (grafts.get i).2.neighborhood_subset_box.choose_spec hx a
      exact ⟨hl,hu.trans (by exact_mod_cast small (Sum.inl i))⟩
    | inr i =>
      apply Set.image_mono
      intro x hx a
      obtain ⟨hl,hu⟩ := cut_neighborhood_subset_box p (cuts.get i) hp hx a
      exact ⟨hl,hu.trans (by exact_mod_cast small (Sum.inr i))⟩
  have inP (s : I) : N₀ s ⊆ P :=
    (incl s).trans (lowerChain_neighborhood_subset d N T b (idx s) (by omega) far.le)
  have dis (s t : I) (hne : s ≠ t) : Disjoint (N₀ s) (N₀ t) := by
    have hh : site s ≠ site t := fun h ↦ hne (idx.injective (Fin.ext (Nat.succ.inj h)))
    exact (lowerChain_neighborhood_disjoint d T b _ _ far hh).mono (incl s) (incl t)
  have disP : Disjoint P (centralReflect v '' P) := lowerChain_reflection_disjoint d N T
  have symH := hullWithReflection_invariance v P
  change centralReflect v '' H = H at symH
  have transfer (b : Bool) (s : I) (A : Set (HostAxis d → ℝ)) :
      (chart (e (b,s))).place (apex (e (b,s))) '' A =
        if b then centralReflect v '' ((L s).place (t s) '' A) else (L s).place (t s) '' A := by
    cases b
    · simp [chart,apex]
    · simpa [chart,apex] using reflection_image_chart (L s) v (t s) A
  have near (b : Bool) (s : I) : NN (e (b,s)) =
      if b then centralReflect v '' N₀ s else N₀ s := by
    cases s with
    | inl i =>
      have hh := transfer b (.inl i)
        (graftCorner (grafts.get i).2.height (closedOrthant (HostAxis d)) (grafts.get i).2.cutHeight)
      change NN (.inl (duplicateSlot grafts (b,i))) = _
      change requestedNeighborhood (grafts++grafts) (cuts++cuts) p chart apex _ = _
      rw [requestedNeighborhood,duplicateSlot_get]
      exact hh
    | inr i =>
      have hh := transfer b (.inr i)
        (graftCorner (cutHeightOn (HostAxis d) p) (closedOrthant (HostAxis d)) (cuts.get i))
      change NN (.inr (duplicateSlot cuts (b,i))) = _
      change requestedNeighborhood (grafts++grafts) (cuts++cuts) p chart apex _ = _
      rw [requestedNeighborhood,duplicateSlot_get]
      exact hh
  have cover (z) : H ⊆ (chart z).place (apex z) '' closedOrthant (HostAxis d) := by
    obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective z
    have hb : H ⊆ (L s).place (t s) '' closedOrthant (HostAxis d) :=
      lowerChain_symmetric_cover d N T (site s) (by dsimp [site]; omega)
    rw [transfer]
    cases b
    · simpa using hb
    · simp only [ite_true]
      rw [← symH]
      exact image_mono hb
  have inside (z) : NN z ⊆ H := by
    obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective z
    rw [near]
    cases b
    · exact (inP s).trans (fun x hx ↦ subset_convexHull ℝ _ (Or.inl hx))
    · exact (image_mono (inP s)).trans (fun x hx ↦ subset_convexHull ℝ _ (Or.inr hx))
  have disj (z z') (hh : z ≠ z') : Disjoint (NN z) (NN z') := by
    obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective z
    obtain ⟨⟨b',s'⟩,rfl⟩ := e.surjective z'
    rw [near,near]
    cases b <;> cases b'
    · exact dis s s' (fun h ↦ hh (by rw [h]))
    · exact disP.mono (inP s) (image_mono (inP s'))
    · exact disP.symm.mono (image_mono (inP s)) (inP s')
    · exact (dis s s' (fun h ↦ hh (by rw [h]))).image (centralReflect_involutive v).injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨G,hopen,hne,hG,hdis⟩ := lowerChain_protected_open d N T b far
  obtain ⟨x₀,hx₀⟩ := hne
  have outside {x} (hx : x ∈ G) (z) : x ∉ NN z := by
    obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective z
    rw [near]
    cases b
    · exact fun hz ↦ disjoint_left.mp (hdis (idx s)) hx (incl s hz)
    · exact fun hz ↦ disjoint_left.mp disP (hG hx) (image_mono (inP s) hz)
  have hGsub : G ⊆ H := fun x hx ↦ subset_convexHull ℝ _ (Or.inl (hG hx))
  have hpos (i : Fin (cuts++cuts).length) : 0 < (cuts++cuts).get i := by
    have hi := List.get_mem (cuts++cuts) i
    exact hm _ ((List.mem_append.mp hi).elim id id)
  obtain ⟨K,hcv,hr,_,hkeep,hcap,hcuts,⟨trace,hhost,hchart,hapex⟩,B,hB⟩ :=
    realize_graft_and_cut_requests_with_charts H
      (hullWithReflection_integral v (lowerChainHost_integral ..)) (convex_convexHull ℝ _)
      (grafts++grafts) (cuts++cuts) p hp hpos chart apex cover inside disj x₀ (hGsub hx₀) (outside hx₀)
  have symK : centralReflect v '' K = K := by
    apply trace.reflect_invariant v
    · rwa [hhost]
    · intro z
      obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective z
      refine ⟨e (!b,s),?_⟩
      have patch (b : Bool) : requestedPatch (grafts++grafts) (cuts++cuts) p (e (b,s)) =
          requestedPatch grafts cuts p s := by
        cases s with
        | inl i =>
          change requestedPatch _ _ _ (.inl (duplicateSlot grafts (b,i))) = _
          rw [requestedPatch,requestedPatch,duplicateSlot_get]
        | inr i =>
          change requestedPatch _ _ _ (.inr (duplicateSlot cuts (b,i))) = _
          rw [requestedPatch,requestedPatch,duplicateSlot_get]
      rw [hchart,hapex,patch,patch,transfer,transfer]
      cases b
      · rfl
      · have inv : ((centralReflect v) ∘ (centralReflect v)) = id :=
          funext (centralReflect_involutive v)
        change centralReflect v '' (centralReflect v '' ((L s).place (t s) '' requestedPatch grafts cuts p s)) =
          ((L s).place (t s) '' requestedPatch grafts cuts p s)
        rw [Set.image_image]
        change (((centralReflect v) ∘ (centralReflect v)) '' _) = _
        rw [inv,image_id]
  have hcenter : ∃ w : HostAxis d → ℤ, v = 2 • w := by
    refine ⟨Sum.elim (fun i ↦ if i = 0 then 0 else (T:ℤ)*(N+3)^2+1) (fun _ ↦ (b:ℤ)+1),?_⟩
    funext j
    rcases j with j | j
    · fin_cases j <;> simp [v,tallMirror,Pi.smul_apply]
    · change (T:ℤ)=2*((b:ℤ)+1)
      simp [T]
  have hKsub : G ⊆ K := fun x hx ↦ hkeep x (hGsub hx) (outside hx)
  refine ⟨K,B,v,trace,hr,hcv,⟨x₀,interior_maximal hKsub hopen hx₀⟩,hcenter,symK,?_,?_,?_⟩
  · intro i
    simpa only [hchart,hapex] using hcap i
  · intro i
    simpa only [hchart,hapex] using hcuts i
  · intro k hk
    rw [hB k hk,List.map_append,List.map_append,List.sum_append,List.sum_append]
    ring

#print axioms realize_doubled_requests
end
end KiwiLean.Wave3_7
