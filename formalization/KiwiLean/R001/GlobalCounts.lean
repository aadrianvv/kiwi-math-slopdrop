import KiwiLean.R001.TaggedAssembly
import KiwiLean.R001.ReindexWitness
import KiwiLean.R001.TraceIndex
import KiwiLean.Wave3_7Realization

/-! Convex realization of the prescribed centered functions at positive dilations.
The face-index and symmetry assertions are separate from this count identity. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Polynomial Finset
noncomputable section

private def profileEval (d k : ℕ) (f : Profile) : ℚ :=
  ∑ j ∈ range (d+1), (k:ℚ)^j * f j k

private theorem residue_eval (d k : ℕ) (E : ℕ → ℚ[X])
    (h : ∀ t j, d < j → (E t).coeff j = (E 0).coeff j) :
    (E k).eval (k:ℚ) = (E 0).eval (k:ℚ) + profileEval d k (ofResidues E) := by
  let L := E k - E 0
  have hc : ∀ j, d+1 ≤ j → L.coeff j = 0 := by
    intro j hj
    simp [L,h _ j (by omega : d < j)]
  have he : L = ∑ j ∈ range (d+1), monomial j (L.coeff j) := by
    ext j
    rw [finsetSum_coeff]
    by_cases hj : j < d+1
    · simp [coeff_monomial, hj]
    · simp [coeff_monomial, hj, hc j (by omega)]
  have ev := congrArg (eval (k:ℚ)) he
  rw [eval_finsetSum] at ev
  simp only [eval_monomial] at ev
  change (E k - E 0).eval (k:ℚ) = _ at ev
  rw [eval_sub] at ev
  rw [sub_eq_iff_eq_add.mp ev, add_comm]
  apply congrArg ((E 0).eval (k:ℚ) + ·)
  apply sum_congr rfl
  intro j _
  simp [L,ofResidues,mul_comm]

private def netCount (J : Type*) [Fintype J] (p k : ℕ)
    (gs : List (GraftRequest J)) (cs : List ℕ) : ℚ :=
  (gs.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum -
  (cs.map fun m ↦ (Nat.card (StrictCut (Fintype.card J) p (m*k)):ℚ)).sum

private def HasCapGenerators {J : Type*} [Fintype J] (d : ℕ) (m : ℕ → ℕ)
    (g : GraftRequest J) : Prop :=
  ∃ i < d, ∃ p, p ∣ m i ∧ Nonempty (CapGenerators g.1 i p)

private theorem local_request (J : Type*) [Fintype J] (d : ℕ) (hJ : Fintype.card J = d+1)
    (m : ℕ → ℕ) (hm : 0 < m d) (v : Profile)
    (hv : v ∈ lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) :
    ∃ (gs : List (GraftRequest J)) (cs : List ℕ) (Q : ℚ[X]),
      (∀ g ∈ gs, HasCapGenerators d m g) ∧ (∀ a ∈ cs, 0 < a) ∧ (v ∈ lowerCapProfiles (d+1) m → cs = []) ∧ ∀ k, 0 < k →
        netCount J (m d) k gs cs = Q.eval (k:ℚ) + profileEval d k v := by
  by_cases hvL : v ∈ lowerCapProfiles (d+1) m
  · obtain ⟨i,hi,E,he,rfl⟩ := hvL
    let n := d+1-i-2
    change ActualCapData n i (m i) E at he
    obtain ⟨p,U,a,b,S,hp,hdiv,hU,ha,_,_,hez,hew⟩ := he
    let q := if b then p*U-1 else 1
    have hq : 0 < q := by
      have hh := Nat.mul_le_mul hp (show 1 ≤ U by omega)
      cases b <;> simp [q]; omega
    let e : WedgeAxis (n+1) i ≃ J := Fintype.equivOfCardEq (by
      simp [WedgeAxis,hJ,n]; omega)
    let G : GraftRequest J :=
      ⟨_, (prepare_wedge_graft n i q p U a hq hp hU ha).some.reindex e⟩
    refine ⟨[G],[], S + E 0, ?_, by simp, fun _ ↦ rfl, ?_⟩
    · intro g hg
      obtain rfl : g = G := List.mem_singleton.mp hg
      exact ⟨i,hi,p,hdiv,⟨(wedge_cap_generators (n+1) i q p U a hq (by omega) hU ha).reindex e⟩⟩
    · intro k hk
      simp only [netCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sub_zero]
      simp only [G, coordImage_count]
      rw [← wedge_scaled_count _ _ _ _ _ _ k hk ha hU]
      rw [show (Nat.card (Wedge (n+1) q p U (a*k) (fun _ : Fin i ↦ 1)
        (fun _ ↦ 1)):ℚ) = _ from hew k,
        residue_eval d k E (fun t j hj ↦ (hez t j (by omega)).trans (hez 0 j (by omega)).symm), eval_add, add_assoc]
  · obtain ⟨r,hr,rfl⟩ := hv.resolve_left hvL
    have hrm := (mem_Ico.mp hr).2
    let E := signedCutPolynomial d (m d) r
    refine ⟨[],[m d-r],E 0,by simp,by simpa using (show 0 < m d-r by omega),fun h ↦ False.elim (hvL h),?_⟩
    intro k _
    simp [netCount,hJ, ← signedCut_eval d (m d) r k hm]
    exact residue_eval d k E (fun t j hj ↦ signedCut_above d (m d) r t j hj)


private theorem profileEval_add (d k : ℕ) (f g : Profile) :
    profileEval d k (f+g) = profileEval d k f + profileEval d k g := by
  simp [profileEval,mul_add,Finset.sum_add_distrib]

private theorem profileEval_smul (d k : ℕ) (D : ℚ) (f : Profile) :
    profileEval d k (D • f) = D * profileEval d k f := by
  rw [profileEval,profileEval,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp [mul_left_comm]

private def copies {α : Type*} (n : ℕ) (xs : List α) := (List.replicate n xs).flatten

private theorem copies_sum {α : Type*} (n : ℕ) (xs : List α) (f : α → ℚ) :
    ((copies n xs).map f).sum = (n:ℚ) * (xs.map f).sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    have h : copies (n+1) xs = xs ++ copies n xs := by simp [copies,List.replicate_succ]
    simp [h,ih,add_mul,add_comm]

private theorem all_requests (J : Type*) [Fintype J] (d : ℕ)
    (hJ : Fintype.card J = d+1) (m : ℕ → ℕ) (hm : 0 < m d)
    (l : List (ℕ × Profile))
    (hl : ∀ t ∈ l, t.2 ∈ lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) :
    ∃ (gs : List (GraftRequest J)) (cs : List ℕ) (Q : ℚ[X]),
      (∀ g ∈ gs, HasCapGenerators d m g) ∧ (∀ a ∈ cs, 0 < a) ∧ ( (∀ t ∈ l, t.2 ∈ lowerCapProfiles (d+1) m) → cs = []) ∧ ∀ k, 0 < k →
        netCount J (m d) k gs cs = Q.eval (k:ℚ) +
          profileEval d k ((l.map fun t ↦ (t.1:ℚ) • t.2).sum) := by
  induction l with
  | nil => exact ⟨[],[],0,by simp,by simp,fun _ ↦ rfl,by simp [netCount,profileEval]⟩
  | cons t l ih =>
    obtain ⟨gs,cs,Q,hgs,hcs,hcs0,hQ⟩ := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
    obtain ⟨gs',cs',Q',hgs',hcs',hcs0',hQ'⟩ :=
      local_request J d hJ m hm t.2 (hl t List.mem_cons_self)
    refine ⟨copies t.1 gs' ++ gs, copies t.1 cs' ++ cs, C (t.1:ℚ) * Q' + Q, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hg
        have he := (List.mem_replicate.mp hxs).2
        exact hgs' g (he ▸ hx)
      · exact hgs g hg
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨xs,hxs,hax⟩ := List.mem_flatten.mp (show a ∈ (List.replicate t.1 cs').flatten from ha)
        exact hcs' a ((List.mem_replicate.mp hxs).2 ▸ hax)
      · exact hcs a ha
    · intro hall
      rw [hcs0' (hall t List.mem_cons_self),hcs0 (fun u hu ↦ hall u (List.mem_cons_of_mem _ hu))]
      simp [copies]
    · intro k hk
      have hnet : netCount J (m d) k (copies t.1 gs' ++ gs) (copies t.1 cs' ++ cs) =
          (t.1:ℚ) * netCount J (m d) k gs' cs' + netCount J (m d) k gs cs := by
        simp only [netCount,List.map_append,List.sum_append,copies_sum]
        ring
      rw [hnet,hQ' k hk,hQ k hk]
      simp only [List.map_cons,List.sum_cons,profileEval_add,profileEval_smul,
        eval_add,eval_mul,eval_C]
      ring

/-- All centered profiles are realized in the lattice count of one
full-dimensional convex rational polytope, up to a common positive integer
scale and an ordinary polynomial. This does not yet prescribe the face indices. -/
theorem convex_count_prescription (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Ico 1 (m d), c r * facetFraction (m d) r k) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (B : ℚ[X]) (D : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < D ∧
      ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (D:ℚ) * (∑ j ∈ range (d+1), (k:ℚ)^j * target j k) := by
  obtain ⟨D,l,hD,hl,he⟩ := allLocalCounts_integral d m hm chain target hperiod hzero
    hhigh c hc hfacet
  have hJ : Fintype.card (HostAxis (d-1)) = d+1 := by simp [HostAxis]; omega
  obtain ⟨gs,cs,Q,_,hcs,_,hQ⟩ := all_requests (HostAxis (d-1)) d hJ m (hm d) l hl
  obtain ⟨K,B,hK,hcv,ho,hB⟩ := realize_requests (d-1) gs cs (m d) (hm d) hcs
  refine ⟨K,B+Q,D,hK,hcv,ho,hD,?_⟩
  intro k hk
  have h := hB k hk
  have hnet := hQ k hk
  rw [he,profileEval_smul] at hnet
  rw [eval_add]
  unfold netCount at hnet
  unfold profileEval at hnet
  linarith

/-- A literal cap marker retains a face, not just its periodic count. -/
private def IsMarker {J : Type*} [Fintype J] (g : GraftRequest J) (i p : ℕ) : Prop :=
  let D := g.2
  ∃ F : Set (J → ℝ),
    IsExposed ℝ (graftCap D.height D.freeRegion D.baseHeight) F ∧ IsClosed F ∧
    (∀ x ∈ F, D.height x < D.baseHeight) ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = i ∧
    ∀ k : ℕ, 0 < k → (
      (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)) ↔ p ∣ k)

private theorem local_marker (J : Type*) [Fintype J] (d i p : ℕ) (hJ : Fintype.card J = d+1)
    (hi : i < d) (hp : 2 ≤ p) (E : ℕ → ℚ[X]) (hE : UnitCapData (d+1-i-2) i p E) :
    ∃ (g : GraftRequest J) (Q : ℚ[X]), IsMarker g i p ∧ Nonempty (CapGenerators g.1 i p) ∧
      ∀ k : ℕ, 0 < k → ((dilatedLattice k g.1).ncard:ℚ) =
        Q.eval (k:ℚ) + profileEval d k (ofResidues E) := by
  let n := d+1-i-2
  let e : WedgeAxis (n+1) i ≃ J := Fintype.equivOfCardEq (by simp [WedgeAxis,hJ,n]; omega)
  obtain ⟨D,F,hf,hfc,hlt,hdim,hidx⟩ := unit_wedge_witness n i p hp e
  obtain ⟨_,hez,S,hew⟩ := hE
  refine ⟨⟨_,D⟩,S + E 0,⟨F,hf,hfc,hlt,hdim,hidx⟩,
    ⟨(wedge_cap_generators (n+1) i 1 p 1 1 (by decide) (by omega) (by decide) (by decide)).reindex e⟩,?_⟩
  intro k hk
  rw [coordImage_count,← wedge_scaled_count _ _ _ _ _ _ _ hk (by decide : 0 < (1:ℕ)) (by decide : 0 < (1:ℕ))]
  simp only [one_mul]
  rw [show (Nat.card (Wedge (n+1) 1 p 1 k (fun _ : Fin i ↦ 1) (fun _ ↦ 1)):ℚ) = _ from hew k,
      residue_eval d k E (fun t j hj ↦ (hez t j (by omega)).trans (hez 0 j (by omega)).symm),eval_add,add_assoc]

private theorem all_markers (J : Type*) [Fintype J] (d : ℕ) (hJ : Fintype.card J = d+1)
    (m : ℕ → ℕ) (I : List ℕ) (E : ℕ → ℕ → ℚ[X])
    (hI : ∀ i ∈ I, i < d ∧ 2 ≤ m i ∧ UnitCapData (d+1-i-2) i (m i) (E i)) :
    ∃ (gs : List (GraftRequest J)) (Q : ℚ[X]),
      (∀ i ∈ I, ∃ g ∈ gs, IsMarker g i (m i)) ∧
      (∀ g ∈ gs, HasCapGenerators d m g) ∧
      ∀ k : ℕ, 0 < k →
        (gs.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum =
          Q.eval (k:ℚ) + profileEval d k ((I.map fun i ↦ ofResidues (E i)).sum) := by
  induction I with
  | nil => exact ⟨[],0,by simp,by simp,by simp [profileEval]⟩
  | cons i I ih =>
    obtain ⟨gs,Q,hw,hgs,hQ⟩ := ih (fun j hj ↦ hI j (List.mem_cons_of_mem _ hj))
    obtain ⟨hi,hp,hE⟩ := hI i List.mem_cons_self
    obtain ⟨g,A,hg,hG,hA⟩ := local_marker J d i (m i) hJ hi hp (E i) hE
    refine ⟨g::gs,A+Q,?_,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨g,List.mem_cons_self,hg⟩
      · obtain ⟨g',hg',h⟩ := hw j hj
        exact ⟨g',List.mem_cons_of_mem _ hg',h⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨i,hi,m i,dvd_refl _,hG⟩
      · exact hgs x hx
    · intro k hk
      simp only [List.map_cons,List.sum_cons,eval_add,profileEval_add,hA k hk,hQ k hk]
      ring

private theorem strict_cut_list (d p : ℕ) (hp : 0 < p) (R : List ℕ) (mult : ℕ → ℕ)
    (hR : ∀ r ∈ R, r < p) :
    let cs := R.flatMap (fun r ↦ List.replicate (mult r) (p-r))
    (∀ a ∈ cs, 0 < a) ∧
    ∃ Q : ℚ[X], ∀ k : ℕ,
      -(cs.map fun a ↦ (Nat.card (StrictCut (d+1) p (a*k)):ℚ)).sum =
        Q.eval (k:ℚ) + profileEval d k ((R.map fun r ↦
          (mult r:ℚ) • ofResidues (signedCutPolynomial d p r)).sum) := by
  induction R with
  | nil => exact ⟨by simp,0,by simp [profileEval]⟩
  | cons r R ih =>
    obtain ⟨hpos,Q,hQ⟩ := ih (fun j hj ↦ hR j (List.mem_cons_of_mem _ hj))
    have hr := hR r List.mem_cons_self
    let E := signedCutPolynomial d p r
    refine ⟨?_, C (mult r:ℚ) * E 0 + Q, ?_⟩
    · intro a ha
      simp only [List.flatMap_cons,List.mem_append] at ha
      rcases ha with ha | ha
      · have he := (List.mem_replicate.mp ha).2
        omega
      · exact hpos a ha
    · intro k
      have hs : -(Nat.card (StrictCut (d+1) p ((p-r)*k)):ℚ) =
          (E 0).eval (k:ℚ) + profileEval d k (ofResidues E) := by
        rw [← signedCut_eval d p r k hp]
        exact residue_eval d k E (fun t j hj ↦ signedCut_above d p r t j hj)
      simp only [List.flatMap_cons,List.map_append,List.map_replicate,List.sum_append,
        List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,eval_add,eval_mul,
        eval_C,profileEval_add,profileEval_smul]
      rw [neg_add,hQ k]
      have hsm := congrArg (fun z : ℚ ↦ (mult r:ℚ)*z) hs
      dsimp only [E] at hsm
      linarith only [hsm]

/-- One polytope simultaneously realizes all coefficient fluctuations and has
a face forcing each prescribed lower index, and a facet for every positive
sawtooth weight. Conversely, every face meets the lattice in its affine
span at every multiple of the requested index of its dimension. -/
theorem convex_count_with_index_witnesses_mode (b : Bool) (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Ico 1 (m d), c r * facetFraction (m d) r k) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (B : ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (b = true → ∃ w : HostAxis (d-1) → ℤ, centralReflect (2 • w) '' K = K) ∧
      (∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (N:ℚ) * (∑ j ∈ range (d+1), (k:ℚ)^j * target j k)) ∧
      (∀ i < d, 2 ≤ m i →
        ∃ F : Set (HostAxis (d-1) → ℝ), IsExposed ℝ K F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = i ∧
          ∀ k : ℕ, 0 < k → (
            (∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
              ((fun x ↦ (k:ℝ) • x) '' F)) ↔ m i ∣ k)) ∧
      (∀ r ∈ Ico 1 (m d), 0 < c r →
        ∃ F : Set (HostAxis (d-1) → ℝ), IsExposed ℝ K F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = d ∧
          ∀ k : ℕ, 0 < k → (
            (∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
              ((fun x ↦ (k:ℝ) • x) '' F)) ↔ m d ∣ r*k)) ∧
      ∀ i ≤ d, ∀ F : Set (HostAxis (d-1) → ℝ),
        IsExposed ℝ K F → F.Nonempty →
        Module.finrank ℝ (affineSpan ℝ F).direction = i →
        ∀ k : ℕ, m i ∣ k → ∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
          ((fun x ↦ (k:ℝ) • x) '' F) := by
  classical
  let J := HostAxis (d-1)
  have hJ : Fintype.card J = d+1 := by simp [J,HostAxis]; omega
  obtain ⟨N₀,D,mult,E,l,hC,hD,hmult,hE,hl,hidentity⟩ :=
    tagged_assembly d m hm chain target hperiod hzero hhigh c hc hfacet
  let I := (range d).filter (fun i ↦ 2 ≤ m i)
  let R := Ico 1 (m d)
  obtain ⟨gs,cs₀,Q,hgs,_,hempty,hQ⟩ := all_requests J d hJ m (hm d) l
    (fun t ht ↦ Or.inl (hl t ht))
  have hQ' := hempty hl
  subst cs₀
  obtain ⟨ms,A,hMs,hms,hA⟩ := all_markers J d hJ m I.toList E (by
    intro i hi
    have hi' : i ∈ I := mem_toList.mp hi
    exact ⟨mem_range.mp (mem_filter.mp hi').1,(mem_filter.mp hi').2,hE i hi'⟩)
  let cs := R.toList.flatMap (fun r ↦ List.replicate (mult r) (m d-r))
  have h := strict_cut_list d (m d) (hm d) R.toList mult
    (fun r hr ↦ (mem_Ico.mp (mem_toList.mp hr)).2)
  obtain ⟨hpos,S,hS⟩ := h
  have ha (a : ℕ) (ha : a ∈ copies D cs) : 0 < a := by
    obtain ⟨xs,hxs,hax⟩ := List.mem_flatten.mp ha
    apply hpos a
    change a ∈ cs
    rw [← (List.mem_replicate.mp hxs).2]
    exact hax
  obtain ⟨K,B,hK,hcv,ho,hsym,hB,hfacets,⟨trace⟩,hw⟩ := realize_requests_preserves_witnesses_mode b (d-1)
    (gs ++ copies D ms) (copies D cs) (m d) (hm d) ha
  let multGeom := geometryMultiplicity b
  refine ⟨K,B+C (multGeom:ℚ)*(Q+C (D:ℚ)*(A+S)),multGeom*(D*N₀),
    hK,hcv,ho,Nat.mul_pos (geometryMultiplicity_pos b) (Nat.mul_pos hD hC),hsym,?_,?_,?_,?_⟩
  · intro k hk
    have hg := hQ k hk
    simp only [netCount,List.map_nil,List.sum_nil,sub_zero] at hg
    have ht := hA k hk
    have hs := hS k
    rw [Finset.sum_map_toList] at ht hs
    have hprofiles := congrArg (profileEval d k) hidentity
    rw [profileEval_add,profileEval_smul,profileEval_smul,profileEval_add] at hprofiles
    have hcount := hB k hk
    simp only [List.map_append,List.sum_append,copies_sum] at hcount
    change ((dilatedLattice k K).ncard:ℚ) = _ at hcount
    rw [show Fintype.card (HostAxis (d-1)) = d+1 from hJ] at hcount
    have combo :
        (gs.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum +
          (D:ℚ)*(ms.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum -
          (D:ℚ)*(cs.map fun m' ↦ (Nat.card (StrictCut (d+1) (m d) (m'*k)):ℚ)).sum =
        Q.eval (k:ℚ) + (D:ℚ)*(A.eval (k:ℚ) + S.eval (k:ℚ)) + ((D*N₀:ℕ):ℚ)*profileEval d k target := by
      rw [hg,ht]
      linarith only [hprofiles,congrArg (fun z : ℚ ↦ (D:ℚ)*z) hs]
    rw [hcount,combo]
    simp only [eval_add,eval_mul,eval_C,Nat.cast_mul]
    change _ = _ + _ * profileEval d k target
    dsimp only [multGeom]
    ring
  · intro i hi hp
    have hiI : i ∈ I := mem_filter.mpr ⟨mem_range.mpr hi,hp⟩
    obtain ⟨g,hg,hmark⟩ := hMs i (mem_toList.mpr hiI)
    have hgc : g ∈ copies D ms :=
      List.mem_flatten.mpr ⟨ms,List.mem_replicate.mpr ⟨hD.ne',rfl⟩,hg⟩
    obtain ⟨s,hs⟩ := List.mem_iff_get.mp
      (List.mem_append_right gs hgc : g ∈ gs ++ copies D ms)
    rw [← hs] at hmark
    obtain ⟨F,hF,hclosed,hbelow,hdim,hidx⟩ := hmark
    obtain ⟨G,hG,hGdim,hGidx⟩ := hw s F hF hclosed hbelow
    exact ⟨G,hG,hGdim.trans hdim,fun k hk ↦ (hGidx k).trans (hidx k hk)⟩

  · intro r hr hrpos
    have hrm := (mem_Ico.mp hr).2
    have hrpos' := (hmult r hr).mpr hrpos
    have hmem : m d-r ∈ cs := by
      exact List.mem_flatMap.mpr ⟨r,mem_toList.mpr hr,
        List.mem_replicate.mpr ⟨hrpos'.ne',rfl⟩⟩
    have hcopy : m d-r ∈ copies D cs :=
      List.mem_flatten.mpr ⟨cs,List.mem_replicate.mpr ⟨hD.ne',rfl⟩,hmem⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hcopy
    obtain ⟨L,t,hF⟩ := hfacets j
    rw [hj] at hF
    let F := graftSection (cutHeightOn J (m d)) (closedOrthant J) ((m d-r:ℕ):ℝ)
    have hM : 0 < m d-r := by omega
    let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    refine ⟨L.place t '' F,hF,?_,?_⟩
    · rw [placed_face_finrank]
      exact (cutSection_finrank (J := J) (m d) (m d-r) (hm d) hM ).trans (by rw [hJ]; omega)
    · intro k hk
      rw [placed_span_index_iff, cutSection_span_index_iff (J := J) (m d) (m d-r) k (hm d) hk]
      have hsum : (m d-r)*k + r*k = m d*k := by rw [← Nat.add_mul,Nat.sub_add_cancel hrm.le]
      have hdiv : m d ∣ (m d-r)*k + r*k := hsum.symm ▸ (dvd_mul_right (m d) k)
      constructor
      · intro h
        simpa using Nat.dvd_sub hdiv h
      · intro h
        rw [add_comm] at hdiv
        simpa using Nat.dvd_sub hdiv h

  · intro j hj F hF hn hdim k hk
    let G := doubledIf b (gs ++ copies D ms)
    have hg : ∀ a : Fin G.length, HasCapGenerators d m (G.get a) := by
      intro a
      have ha' : G.get a ∈ G := List.get_mem ..
      rcases List.mem_append.mp ((mem_doubledIf b _ _).mp ha') with hm' | hm'
      · exact hgs _ hm'
      · obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hm'
        exact hms _ ((List.mem_replicate.mp hxs).2 ▸ hx)
    let dim (a : Fin G.length) : ℕ := (hg a).choose
    let den (a : Fin G.length) : ℕ := (hg a).choose_spec.2.choose
    let cap (a : Fin G.length) : CapGenerators (G.get a).1 (dim a) (den a) :=
      (hg a).choose_spec.2.choose_spec.2.some
    let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    apply trace_upper_index G (doubledIf b (copies D cs)) (m d) (hm d)
      (fun a h ↦ ha a ((mem_doubledIf b _ _).mp h)) trace dim den cap hF hn k
    · intro a hle
      exact (hg a).choose_spec.2.choose_spec.1.trans
        ((chain j (dim a) (hdim ▸ hle)).trans hk)
    · intro _ _
      exact (chain j d hj).trans hk

/-- The non-symmetry mode, retaining the original interface. -/
theorem convex_count_with_index_witnesses (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Ico 1 (m d), c r * facetFraction (m d) r k) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (B : ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (N:ℚ) * (∑ j ∈ range (d+1), (k:ℚ)^j * target j k)) ∧
      (∀ i < d, 2 ≤ m i →
        ∃ F : Set (HostAxis (d-1) → ℝ), IsExposed ℝ K F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = i ∧
          ∀ k : ℕ, 0 < k → (
            (∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
              ((fun x ↦ (k:ℝ) • x) '' F)) ↔ m i ∣ k)) ∧
      (∀ r ∈ Ico 1 (m d), 0 < c r →
        ∃ F : Set (HostAxis (d-1) → ℝ), IsExposed ℝ K F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = d ∧
          ∀ k : ℕ, 0 < k → (
            (∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
              ((fun x ↦ (k:ℝ) • x) '' F)) ↔ m d ∣ r*k)) ∧
      ∀ i ≤ d, ∀ F : Set (HostAxis (d-1) → ℝ),
        IsExposed ℝ K F → F.Nonempty →
        Module.finrank ℝ (affineSpan ℝ F).direction = i →
        ∀ k : ℕ, m i ∣ k → ∃ z : HostAxis (d-1) → ℤ, castPoint z ∈ affineSpan ℝ
          ((fun x ↦ (k:ℝ) • x) '' F) := by
  obtain ⟨K,B,N,hK,hcv,hi,hN,_,hcount,h1,h2,h3⟩ :=
    convex_count_with_index_witnesses_mode false d hd m hm chain target hperiod hzero hhigh c hc hfacet
  exact ⟨K,B,N,hK,hcv,hi,hN,hcount,h1,h2,h3⟩

#print axioms convex_count_with_index_witnesses_mode
#print axioms convex_count_with_index_witnesses

#print axioms convex_count_prescription
end
end KiwiLean.R001
