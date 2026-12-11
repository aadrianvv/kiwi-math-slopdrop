import KiwiLean.WestDiagonal.WestProfileActualCorrect
import KiwiLean.WestDiagonal.WestActualProfileLeaf
import KiwiLean.WestDiagonal.WestGappedWeightSum

open scoped BigOperators
namespace KiwiLean.Wave56_7

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def westProfileIndex : Finset (List Nat × Array (Option Nat)) :=
  markerWords.toFinset.biUnion fun o => ((profileLeafStates o (Array.replicate 9 none) 10).toFinset.image
    (fun p => (o,p)))

theorem westProfileIndex_mem {o : List Nat} {p : Array (Option Nat)} :
    (o,p)∈westProfileIndex ↔ o∈markerWords ∧ p∈profileLeafStates o (Array.replicate 9 none) 10 := by
  simp [westProfileIndex]

attribute [irreducible] westProfileIndex

def westProfileLanguage (n : Nat) (q : List Nat × Array (Option Nat)) : Finset (List Nat) :=
  westGappedWords (q.1.map (westMarkDecode n)) q.2.toList (westOrdinaryAlphabet n)

def westBadWordsFinset (n : Nat) : Finset (List Nat) :=
  (westWordsFinset (List.range' 1 n).toFinset).filter
    (fun w => (westStackSort^[n-4]) w ≠ List.range' 1 n)

theorem westWords_range_iff {n : Nat} {w : List Nat} :
    w∈westWordsFinset (List.range' 1 n).toFinset ↔ w.Perm (List.range' 1 n) := by
  rw [mem_westWordsFinset]
  constructor
  · intro ⟨hN,hS⟩
    exact (List.perm_ext_iff_of_nodup hN List.nodup_range').mpr
      (fun a => by simpa only [List.mem_toFinset] using (show a∈w.toFinset ↔ a∈(List.range' 1 n).toFinset by rw [hS]))
  · intro h
    exact ⟨h.nodup_iff.mpr List.nodup_range',by ext a; simpa only [List.mem_toFinset] using h.mem_iff⟩

private theorem westProfiles_span_word {n : Nat} (hn : 8≤n) {w : List Nat}
    (hw : w∈westBadWordsFinset n) :
    ∃! q : List Nat × Array (Option Nat), q∈westProfileIndex ∧ w∈westProfileLanguage n q := by
  obtain ⟨hw,hd⟩ := Finset.mem_filter.mp hw
  obtain ⟨o,⟨ho,hO⟩,hou⟩ := westActualWords_marker_order hn hw
  let ms := o.map (westMarkDecode n)
  let gs := westGapBlocks ms w
  obtain ⟨hL,hA,hOrd⟩ := westActual_decomposition hn hw ho hO
  change gs.length=9 at hL
  change westAssemble ms gs = w at hA
  change ∀ g∈gs, ∀ a∈g, a∈westOrdinaryAlphabet n at hOrd
  have P := westMarkerWords_decoded hn ho
  have Hset : ms.toFinset = (westActualMarkers n).toFinset := by
    ext a
    simp [ms,P.mem_iff]
  have Hn := P.nodup_iff.mpr (westActualMarkers_nodup n hn)
  have hApart : ∀ a∈ms, a∉westOrdinaryAlphabet n :=
    fun a ha => westActualMarkers_disj hn (P.mem_iff.mp ha)
  have hfilter : (w.filter fun a => a∈ms) = ms := by
    simpa [ms,P.mem_iff] using hO
  have hmem : w∈westWordsFinset (westOrdinaryAlphabet n∪ms.toFinset) := by
    rwa [Hset,westActualMarkers_cover n hn]
  have good : profileBad o (westActualProfile gs) = .ok true :=
    (profileBad_correct hn ho hL hOrd hA (westWords_range_iff.mp hw) hO).mpr hd
  obtain ⟨p,⟨hp,hpr⟩,hpu⟩ := westActualProfile_leaf gs good
  have hC : ∀ a∈profileLeafStates o (Array.replicate 9 none) 10,
      ProfileRefines a (westActualProfile gs) ↔
      List.Forall₂ westGapAccept a.toList (westGapSizes ms w) := by
    intro a ha
    have Hsize : a.size=9 := by simpa using profileLeafStates_size ha
    rw [westActualProfile_eq,← westGapBlocks_sizes]
    exact westCompleteGapState_match Hsize (by simpa [gs] using hL)
  refine ⟨(o,p),⟨westProfileIndex_mem.mpr ⟨ho,hp⟩,
    (westGappedWords_iff Hn hApart).mpr ⟨hmem,hfilter,(hC p hp).mp hpr⟩⟩,?_⟩
  rintro ⟨o',p'⟩ ⟨hPair,hW⟩
  obtain ⟨ho',hp'⟩ := westProfileIndex_mem.mp hPair
  have P' := westMarkerWords_decoded hn ho'
  have ⟨_,hOO,_⟩ := (westGappedWords_iff
    (P'.nodup_iff.mpr (westActualMarkers_nodup n hn))
    (fun a ha => westActualMarkers_disj hn (P'.mem_iff.mp ha))).mp hW
  have hh : o'=o := hou _ ⟨ho',by simpa [P'.mem_iff] using hOO⟩
  subst o'
  have Hcompat := ((westGappedWords_iff Hn hApart).mp hW).2.2
  have Hsame : p'=p := hpu _ ⟨hp',(hC p' hp').mpr Hcompat⟩
  exact congrArg (fun q => (o,q)) Hsame

theorem westProfileLanguage_bad {n : Nat} (hn : 8≤n) {q : List Nat × Array (Option Nat)}
    (hq : q∈westProfileIndex) {w : List Nat} (hw : w∈westProfileLanguage n q) :
    w∈westBadWordsFinset n := by
  obtain ⟨o,p⟩ := q
  obtain ⟨ho,hp⟩ := westProfileIndex_mem.mp hq
  let ms := o.map (westMarkDecode n)
  let gs := westGapBlocks ms w
  have P := westMarkerWords_decoded hn ho
  have Hset : ms.toFinset = (westActualMarkers n).toFinset := by
    ext a
    simp [ms,P.mem_iff]
  have Hn := P.nodup_iff.mpr (westActualMarkers_nodup n hn)
  have hApart : ∀ a∈ms, a∉westOrdinaryAlphabet n :=
    fun a ha => westActualMarkers_disj hn (P.mem_iff.mp ha)
  obtain ⟨hW,hO,hF⟩ := (westGappedWords_iff Hn hApart).mp hw
  have hN : w∈westWordsFinset (List.range' 1 n).toFinset := by
    rwa [Hset,westActualMarkers_cover n hn] at hW
  have hOM : (w.filter fun a => a∈westActualMarkers n)=ms := by
    simp [P.mem_iff] at hO
    exact hO
  obtain ⟨hL,hA,hOrd⟩ := westActual_decomposition hn hN ho hOM
  change gs.length=9 at hL
  change westAssemble ms gs = w at hA
  change ∀ g∈gs, ∀ a∈g, a∈westOrdinaryAlphabet n at hOrd
  have hSize : p.size=9 := by simpa using profileLeafStates_size hp
  have hR : ProfileRefines p (westActualProfile gs) := by
    rw [westActualProfile_eq]
    apply (westCompleteGapState_match hSize (by simpa using hL)).mpr
    simpa [gs,westGapBlocks_sizes] using hF
  have hGood := profileBad_refines hR (profileLeafStates_extends hp).2
  exact Finset.mem_filter.mpr ⟨hN,
    (profileBad_correct hn ho hL hOrd hA (westWords_range_iff.mp hN) hOM).mp hGood⟩

theorem westBadWords_eq_biUnion {n : Nat} (hn : 8≤n) :
    westBadWordsFinset n = westProfileIndex.biUnion (westProfileLanguage n) := by
  ext w
  constructor
  · intro h
    obtain ⟨q,hq,-⟩ := westProfiles_span_word hn h
    exact Finset.mem_biUnion.mpr ⟨q,hq.1,hq.2⟩
  · intro h
    obtain ⟨q,hq,hw⟩ := Finset.mem_biUnion.mp h
    exact westProfileLanguage_bad hn hq hw

theorem westBadWords_sum_split {n : Nat} (hn : 8≤n) {M : Type*} [AddCommMonoid M]
    (F : List Nat → M) :
    ∑ w ∈ westBadWordsFinset n, F w =
      ∑ q ∈ westProfileIndex, ∑ w ∈ westProfileLanguage n q, F w := by
  rw [westBadWords_eq_biUnion hn]
  apply Finset.sum_biUnion
  intro q hq q' hq' hne
  apply Finset.disjoint_left.mpr
  intro w hW hW'
  obtain ⟨u,hu,HU⟩ := westProfiles_span_word hn (westProfileLanguage_bad hn hq hW)
  exact hne ((HU _ ⟨hq,hW⟩).trans (HU _ ⟨hq',hW'⟩).symm)

#print axioms westBadWords_sum_split
end KiwiLean.Wave56_7
