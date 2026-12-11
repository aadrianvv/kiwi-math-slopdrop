import KiwiLean.WestDiagonal.WestGappedWords

namespace KiwiLean.Wave56_7

def westGapSizes : List Nat → List Nat → List Nat
  | [], w => [w.length]
  | m::ms, w =>
    (w.takeWhile (· != m)).length :: westGapSizes ms ((w.dropWhile (· != m)).tail)

theorem westGapSizes_split {m : Nat} {ms l r : List Nat} (h : m∉l) :
    westGapSizes (m::ms) (l++m::r) = l.length :: westGapSizes ms r := by
  have H (a : Nat) (ha : a∈l) : (a != m)=true := by
    have e : a≠m := fun e => h (e ▸ ha)
    simp [e]
  simp [westGapSizes,List.takeWhile_append_of_pos H,List.dropWhile_append_of_pos H]

theorem westGappedWords_complete {s : Finset Nat} {ms : List Nat} {cs : List (Option Nat)}
    (hn : ms.Nodup) (hd : ∀ a ∈ ms, a ∉ s) {w : List Nat}
    (hw : w∈westWordsFinset (s ∪ ms.toFinset))
    (hO : (w.filter fun a => a ∈ ms) = ms)
    (hG : List.Forall₂ westGapAccept cs (westGapSizes ms w)) :
    w∈westGappedWords ms cs s := by
  induction ms generalizing s cs w with
  | nil =>
    cases cs with
    | nil => cases hG
    | cons c cs =>
      simp only [westGapSizes,List.forall₂_cons] at hG
      obtain ⟨hc,hG⟩ := hG
      cases hG
      have hw' : w∈westWordsFinset s := by simpa using hw
      have HL : w.length=s.card := by
        rw [← (mem_westWordsFinset.mp hw').2,List.toFinset_card_of_nodup (mem_westWordsFinset.mp hw').1]
      simpa [westGappedWords,← HL,hc] using hw'
  | cons m ms ih =>
    have hm : m∉s∪ms.toFinset := by simp [hd m (by simp : m ∈ m::ms),(List.nodup_cons.mp hn).1]
    have he : s ∪ (m::ms).toFinset = insert m (s ∪ ms.toFinset) := by ext a; simp
    rw [he] at hw
    obtain ⟨l,r,rfl,hLS,hL,hR⟩ := westSplit_surject hm hw
    have hmL : m∉l := fun h => hm (hLS (List.mem_toFinset.mpr h))
    have hmR : m∉r := fun h =>
      hm (Finset.mem_sdiff.mp ((mem_westWordsFinset.mp hR).2 ▸ List.mem_toFinset.mpr h)).1
    let pred : Nat → Bool := fun a => decide (a∈m::ms)
    have hOL : l.filter pred = [] ∧ r.filter pred = ms := by
      have E : l.filter pred ++ m::r.filter pred = [] ++ m::ms := by
        have hP : decide (m∈m::ms) = true := decide_eq_true (by simp)
        simpa only [pred,List.filter_append,List.filter_cons,hP,ite_true,List.nil_append] using hO
      obtain ⟨h₁,_,h₂⟩ := (List.append_cons_inj_of_notMem
        (fun h => hmL (List.mem_filter.mp h).1)
        (fun h => hmR (List.mem_filter.mp h).1)).mp E
      exact ⟨h₁,h₂⟩
    have hLs : l.toFinset ⊆ s := by
      intro a ha
      rcases Finset.mem_union.mp (hLS ha) with h | h
      · exact h
      · have hb : a∈l.filter pred :=
          List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,decide_eq_true (List.mem_cons_of_mem _ (List.mem_toFinset.mp h))⟩
        simp [hOL.1] at hb
    have hRalph : (s∪ms.toFinset) \ l.toFinset = (s\l.toFinset)∪ms.toFinset := by
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
      by_cases h : a∈ms
      · have hnot : a∉l := fun hh => hd _ (by simp [h]) (hLs (List.mem_toFinset.mpr hh))
        simp [h,hnot]
      · simp [h]
    rw [hRalph] at hR
    have hOR : (r.filter fun a => a∈ms)=ms := by
      have EQ : r.filter pred = (r.filter fun a => a∈ms) := by
        apply List.filter_congr
        intro a ha
        have hne : a≠m := fun e => hmR (e ▸ ha)
        simp [pred,hne]
      exact EQ.symm.trans hOL.2
    rw [westGapSizes_split hmL] at hG
    cases cs with
    | nil => cases hG
    | cons c cs =>
      obtain ⟨hc,hRest⟩ := List.forall₂_cons.mp hG
      have hi := ih (List.nodup_cons.mp hn).2 (fun a ha h =>
        hd _ (by simp [ha]) (Finset.mem_sdiff.mp h).1) hR hOR hRest
      have hLen : l.length=l.toFinset.card := (List.toFinset_card_of_nodup (mem_westWordsFinset.mp hL).1).symm
      rw [hLen] at hc
      exact Finset.mem_image.mpr ⟨⟨l.toFinset,l,r⟩,by
        simp only [westGapChoices,Finset.mem_sigma,Finset.mem_filter,Finset.mem_powerset,
          Finset.mem_product]
        exact ⟨⟨hLs,hc⟩,hL,hi⟩,rfl⟩

theorem westGappedWords_gap_sizes {s : Finset Nat} {ms : List Nat} {cs : List (Option Nat)}
    (hd : ∀ a∈ms, a∉s) {w : List Nat} (h : w∈westGappedWords ms cs s) :
    List.Forall₂ westGapAccept cs (westGapSizes ms w) := by
  induction ms generalizing s cs w with
  | nil =>
    cases cs with
    | nil => simp [westGappedWords] at h
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [westGappedWords] at h
        split at h
        · rename_i hAccept
          have EQ : w.length = s.card := by
            rw [← (mem_westWordsFinset.mp h).2,List.toFinset_card_of_nodup (mem_westWordsFinset.mp h).1]
          simp only [westGapSizes,List.forall₂_cons,EQ]
          exact ⟨hAccept,List.Forall₂.nil⟩
        · simp at h
      | cons a cs => simp [westGappedWords] at h
  | cons m ms ih =>
    cases cs with
    | nil => simp [westGappedWords] at h
    | cons c cs =>
      simp only [westGappedWords,Finset.mem_image] at h
      obtain ⟨⟨u,l,r⟩,h,rfl⟩ := h
      simp only [westGapChoices,Finset.mem_sigma,Finset.mem_filter,Finset.mem_powerset,
        Finset.mem_product] at h
      have hCard : l.length=u.card := by
        rw [← (mem_westWordsFinset.mp h.2.1).2,List.toFinset_card_of_nodup (mem_westWordsFinset.mp h.2.1).1]
      have hM : m∉l := fun h' => hd m (by simp)
        (h.1.1 ((mem_westWordsFinset.mp h.2.1).2 ▸ List.mem_toFinset.mpr h'))
      change List.Forall₂ westGapAccept (c::cs) (westGapSizes (m::ms) (l++m::r))
      rw [westGapSizes_split hM,List.forall₂_cons,hCard]
      exact ⟨h.1.2,ih (fun a ha h' => hd _ (by simp [ha]) (Finset.mem_sdiff.mp h').1) h.2.2⟩

theorem westGappedWords_iff {s : Finset Nat} {ms : List Nat} {cs : List (Option Nat)}
    (hn : ms.Nodup) (hd : ∀ a ∈ ms, a ∉ s) {w : List Nat} :
    w∈westGappedWords ms cs s ↔ w∈westWordsFinset (s ∪ ms.toFinset) ∧
      (w.filter fun a => a ∈ ms)=ms ∧
      List.Forall₂ westGapAccept cs (westGapSizes ms w) := by
  constructor
  · intro h
    obtain ⟨hW,hM⟩ := westGappedWords_support hn hd h
    exact ⟨hW,hM,westGappedWords_gap_sizes hd h⟩
  · rintro ⟨hW,hM,hG⟩
    exact westGappedWords_complete hn hd hW hM hG

#print axioms westGappedWords_iff
#print axioms westGappedWords_complete
end KiwiLean.Wave56_7
