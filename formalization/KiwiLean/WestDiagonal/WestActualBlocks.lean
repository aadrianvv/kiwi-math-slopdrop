import KiwiLean.WestDiagonal.WestGappedComplete

namespace KiwiLean.Wave56_7

def westGapBlocks : List Nat → List Nat → List (List Nat)
  | [], w => [w]
  | m::ms,w => w.takeWhile (· != m) :: westGapBlocks ms ((w.dropWhile (· != m)).tail)

def westAssemble : List Nat → List (List Nat) → List Nat
  | [], L => L.flatten
  | _, [] => []
  | m::ms,l::ls => l++m::westAssemble ms ls

theorem westGapBlocks_sizes (ms w : List Nat) :
    (westGapBlocks ms w).map List.length = westGapSizes ms w := by
  induction ms generalizing w with
  | nil => rfl
  | cons m ms ih => simp only [westGapBlocks,westGapSizes,List.map_cons,ih]

theorem westGapBlocks_length (ms w : List Nat) :
    (westGapBlocks ms w).length = ms.length+1 := by
  induction ms generalizing w with
  | nil => rfl
  | cons m ms ih => simp [westGapBlocks,ih,Nat.add_comm]

theorem westGapBlocks_split {m : Nat} {ms l r : List Nat} (h : m∉l) :
    westGapBlocks (m::ms) (l++m::r) = l :: westGapBlocks ms r := by
  have H (a : Nat) (ha : a∈l) : (a != m)=true := by
    have e : a≠m := fun e => h (e ▸ ha)
    simp [e]
  simp [westGapBlocks,List.takeWhile_append_of_pos H,List.dropWhile_append_of_pos H]

theorem westGappedWords_blocks {s : Finset Nat} {ms : List Nat} {cs : List (Option Nat)}
    (hd : ∀ a∈ms, a∉s) {w : List Nat} (h : w∈westGappedWords ms cs s) :
    westAssemble ms (westGapBlocks ms w) = w ∧
      ∀ l ∈ westGapBlocks ms w, ∀ a∈l, a∈s := by
  induction ms generalizing s cs w with
  | nil =>
    cases cs with
    | nil => simp [westGappedWords] at h
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [westGappedWords] at h
        split at h
        · refine ⟨by simp [westAssemble,westGapBlocks],?_⟩
          intro l hl a ha
          rw [westGapBlocks,List.mem_singleton] at hl
          subst l
          exact (mem_westWordsFinset.mp h).2 ▸ List.mem_toFinset.mpr ha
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
      change westAssemble (m::ms) (westGapBlocks (m::ms) (l++m::r)) = l++m::r ∧
        ∀ L ∈ westGapBlocks (m::ms) (l++m::r), ∀ a∈L, a∈s
      have hM : m∉l := fun h' => hd m (by simp)
        (h.1.1 ((mem_westWordsFinset.mp h.2.1).2 ▸ List.mem_toFinset.mpr h'))
      obtain ⟨hEq,hOrd⟩ := ih (fun a ha h' => hd _ (by simp [ha]) (Finset.mem_sdiff.mp h').1) h.2.2
      rw [westGapBlocks_split hM]
      refine ⟨by simp [westAssemble,hEq],?_⟩
      intro L hL a ha
      rcases List.mem_cons.mp hL with rfl | hL
      · exact h.1.1 ((mem_westWordsFinset.mp h.2.1).2 ▸ List.mem_toFinset.mpr ha)
      · exact (Finset.mem_sdiff.mp (hOrd L hL a ha)).1

#print axioms westGappedWords_blocks
end KiwiLean.Wave56_7
