import KiwiLean.R001.AssemblyCounts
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

private theorem local_request (J : Type*) [Fintype J] (d : ℕ) (hJ : Fintype.card J = d+1)
    (m : ℕ → ℕ) (hm : 0 < m d) (v : Profile)
    (hv : v ∈ lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) :
    ∃ (gs : List (GraftRequest J)) (cs : List ℕ) (Q : ℚ[X]),
      (∀ a ∈ cs, 0 < a) ∧ ∀ k, 0 < k →
        netCount J (m d) k gs cs = Q.eval (k:ℚ) + profileEval d k v := by
  rcases hv with hv | hv
  · obtain ⟨i,hi,E,he,rfl⟩ := hv
    let n := d+1-i-2
    change ActualCapData n i (m i) E at he
    obtain ⟨p,U,a,b,S,hp,_,hU,ha,_,_,hez,hew⟩ := he
    let q := if b then p*U-1 else 1
    have hq : 0 < q := by
      have hh := Nat.mul_le_mul hp (show 1 ≤ U by omega)
      cases b <;> simp [q]; omega
    let e : WedgeAxis (n+1) i ≃ J := Fintype.equivOfCardEq (by
      simp [WedgeAxis,hJ,n]; omega)
    let G : GraftRequest J :=
      ⟨_, (prepare_wedge_graft n i q p U a hq hp hU ha).some.reindex e⟩
    refine ⟨[G],[], S + E 0, by simp, ?_⟩
    intro k hk
    simp only [netCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sub_zero]
    simp only [G, coordImage_count]
    rw [← wedge_scaled_count _ _ _ _ _ _ k hk ha hU]
    rw [show (Nat.card (Wedge (n+1) q p U (a*k) (fun _ : Fin i ↦ 1)
      (fun _ ↦ 1)):ℚ) = _ from hew k,
      residue_eval d k E (fun t j hj ↦ (hez t j (by omega)).trans (hez 0 j (by omega)).symm), eval_add, add_assoc]
  · obtain ⟨r,hr,rfl⟩ := hv
    have hrm := (mem_Ico.mp hr).2
    let E := signedCutPolynomial d (m d) r
    refine ⟨[],[m d-r],E 0,by simpa using (show 0 < m d-r by omega),?_⟩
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
      (∀ a ∈ cs, 0 < a) ∧ ∀ k, 0 < k →
        netCount J (m d) k gs cs = Q.eval (k:ℚ) +
          profileEval d k ((l.map fun t ↦ (t.1:ℚ) • t.2).sum) := by
  induction l with
  | nil => exact ⟨[],[],0,by simp,by simp [netCount,profileEval]⟩
  | cons t l ih =>
    obtain ⟨gs,cs,Q,hcs,hQ⟩ := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
    obtain ⟨gs',cs',Q',hcs',hQ'⟩ :=
      local_request J d hJ m hm t.2 (hl t List.mem_cons_self)
    refine ⟨copies t.1 gs' ++ gs, copies t.1 cs' ++ cs, C (t.1:ℚ) * Q' + Q, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨xs,hxs,hax⟩ := List.mem_flatten.mp (show a ∈ (List.replicate t.1 cs').flatten from ha)
        exact hcs' a ((List.mem_replicate.mp hxs).2 ▸ hax)
      · exact hcs a ha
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
  obtain ⟨gs,cs,Q,hcs,hQ⟩ := all_requests (HostAxis (d-1)) d hJ m (hm d) l hl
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

#print axioms convex_count_prescription
end
end KiwiLean.R001
