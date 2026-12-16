import KiwiLean.R404.TriangularCrosscutExcursionSide

/-! R404: bracket an edge by the nearest contacts on each side
(or a rectangle endpoint if that side has no contact), with no
intermediate contacts. The actual graph-path slice retains that
edge and retains all needed support information. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem exists_contact_bracket (P : ℕ → Prop) {N k : ℕ} (hk : k < N)
    (hP : ∃ n ≤ N, P n) :
    ∃ i j, i ≤ k ∧ k < j ∧ j ≤ N ∧ (P i ∨ i = 0) ∧ (P j ∨ j = N) ∧
      (P i ∨ P j) ∧ ∀ n, i < n → n < j → ¬ P n := by
  let L (n : ℕ) := P n ∨ n = 0
  let R (n : ℕ) := k < n ∧ n ≤ N ∧ (P n ∨ n = N)
  have hR : ∃ n, R n := ⟨N,hk,le_rfl,Or.inr rfl⟩
  let i := Nat.findGreatest L k
  let j := Nat.find hR
  have hiK : i ≤ k := Nat.findGreatest_le _
  have hi : P i ∨ i = 0 := Nat.findGreatest_spec (P := L) (Nat.zero_le k) (Or.inr rfl)
  obtain ⟨hjK,hjN,hj⟩ := Nat.find_spec hR
  have hNone (n : ℕ) (hin : i < n) (hnj : n < j) : ¬ P n := by
    intro hn
    by_cases hnk : n ≤ k
    · exact (Nat.findGreatest_is_greatest (P := L) hin hnk) (Or.inl hn)
    · exact (Nat.find_min hR hnj) ⟨by omega,hnj.le.trans hjN,Or.inl hn⟩
  have hEither : P i ∨ P j := by
    obtain ⟨n,hnN,hn⟩ := hP
    by_cases hnk : n ≤ k
    · have hni : n ≤ i := Nat.le_findGreatest (P := L) hnk (Or.inl hn)
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inl (show P i from (show n = i by omega) ▸ hn)
    · have hjn : j ≤ n := Nat.find_min' hR ⟨by omega,hnN,Or.inl hn⟩
      rcases hj with h | h
      · exact Or.inr h
      · exact Or.inr (show P j from (show n = j by omega) ▸ hn)
  exact ⟨i,j,hiK,hjK,hjN,hi,hj,hEither,hNone⟩

namespace SimpleGraphWalk

variable {U : Set Site} {a b : U}

def cut (p : (siteInducedGraph U).Walk a b) (i j : ℕ) (hij : i ≤ j) :
    (siteInducedGraph U).Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j-i)).copy rfl (by rw [SimpleGraph.Walk.drop_getVert,Nat.add_sub_of_le hij])

theorem cut_length (p : (siteInducedGraph U).Walk a b) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : (cut p i j hij).length = j-i := by
  simp only [cut,SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length]
  exact inf_eq_left.mpr (Nat.sub_le_sub_right hj i)

theorem cut_getVert (p : (siteInducedGraph U).Walk a b) {i j : ℕ}
    (hij : i ≤ j) {k : ℕ} (hk : k ≤ j-i) :
    (cut p i j hij).getVert k = p.getVert (i+k) := by
  simp only [cut,SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.take_getVert,
    SimpleGraph.Walk.drop_getVert,inf_eq_right.mpr hk]

theorem cut_isPath (p : (siteInducedGraph U).Walk a b) (hp : p.IsPath) {i j : ℕ}
    (hij : i ≤ j) : (cut p i j hij).IsPath := by
  simpa only [cut,SimpleGraph.Walk.isPath_copy] using (hp.drop i).take (j-i)

theorem mem_support_cut (p : (siteInducedGraph U).Walk a b) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) {x : U} (hx : x ∈ (cut p i j hij).support) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  obtain ⟨k,he,hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rw [cut_length p hij hj] at hk
  exact ⟨i+k,by omega,by omega,(cut_getVert p hij hk).symm.trans he⟩

theorem edgeImage_subset_trace_cut (p : (siteInducedGraph U).Walk a b) {i j k : ℕ}
    (hi : i ≤ k) (hk : k < j) (hj : j ≤ p.length) :
    edgeImage (p.getVert k).val (p.getVert (k+1)).val ⊆ graphWalkTrace (cut p i j (by omega)) := by
  intro z hz
  have hij : i ≤ j := by omega
  rw [graphWalkTrace_indexed]
  have hkl : k-i < (cut p i j hij).length := by rw [cut_length p hij hj]; omega
  refine mem_iUnion.mpr ⟨⟨k-i,hkl⟩,?_⟩
  change z ∈ edgeImage ((cut p i j hij).getVert (k-i)).val ((cut p i j hij).getVert (k-i+1)).val
  rwa [cut_getVert p hij (show k-i ≤ j-i by omega),cut_getVert p hij (show k-i+1 ≤ j-i by omega),
    show i+(k-i) = k by omega,show i+(k-i+1) = k+1 by omega]

end SimpleGraphWalk

theorem graphWalkTrace_copy {U : Set Site} {a b a' b' : U}
    (p : (siteInducedGraph U).Walk a b) (ha : a = a') (hb : b = b') :
    graphWalkTrace (p.copy ha hb) = graphWalkTrace p := by
  subst a'; subst b'; rfl

theorem graphWalkTrace_reverse {U : Set Site} {a b : U}
    (p : (siteInducedGraph U).Walk a b) : graphWalkTrace p.reverse = graphWalkTrace p := by
  ext z
  constructor
  · rintro ⟨d,hd,hz⟩
    exact ⟨d.symm,SimpleGraph.Walk.mem_darts_reverse.mp hd,
      (edgeImage_symm d.fst.val d.snd.val) ▸ hz⟩
  · rintro ⟨d,hd,hz⟩
    refine ⟨d.symm,SimpleGraph.Walk.mem_darts_reverse.mpr ?_,
      (edgeImage_symm d.fst.val d.snd.val) ▸ hz⟩
    simpa only [SimpleGraph.Dart.symm_symm] using hd

#print axioms exists_contact_bracket
#print axioms SimpleGraphWalk.edgeImage_subset_trace_cut

end KiwiLean.R404.Triangular
