import KiwiLean.S0047.SparseMN

/-! Compact finite sparse-cache reflection. An arbitrary array may be supplied. Search indices
and sorting keys only guide the search; an unsorted array, key collision, or bogus value cannot
certify a false character, and the proof never needs a global sortedness or key-injectivity claim. -/
namespace KiwiLean.S0047

structure MNEntry where
  shape : List ℕ
  cycles : List ℕ
  value : ℤ
  sortKey : ℕ
  deriving DecidableEq, Inhabited

def cachedRowsCode (w : List ℕ) : ℕ := w.foldl (fun s a => s*128+a) 1

def cachedStateCode (u c : List ℕ) : ℕ := Nat.pair (cachedRowsCode u) (cachedRowsCode c)

def cacheLookupAux (entries : Array MNEntry) (u c : List ℕ) (key : ℕ) : ℕ → ℕ → ℕ → Option ℤ
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo < hi then
      let i := (lo+hi)/2
      match entries[i]? with
      | none => none
      | some e => if e.shape=u ∧ e.cycles=c then some e.value
          else if key < e.sortKey then cacheLookupAux entries u c key fuel lo i
          else cacheLookupAux entries u c key fuel (i+1) hi
    else none

def indexedMN (entries : Array MNEntry) (fuel : ℕ) : MNCache :=
  fun u c => cacheLookupAux entries u c (cachedStateCode u c) fuel 0 entries.size

private theorem lookup_is_cited (entries : Array MNEntry) (u c : List ℕ) (key : ℕ) (fuel lo hi : ℕ)
    (z : ℤ) (h : cacheLookupAux entries u c key fuel lo hi = some z) :
    ∃ e ∈ entries, e.shape = u ∧ e.cycles = c ∧ e.value = z := by
  induction fuel generalizing lo hi with
  | zero => simp [cacheLookupAux] at h
  | succ f ih =>
    simp only [cacheLookupAux] at h
    split at h
    · split at h
      · contradiction
      next e he =>
        split at h
        next hu => exact ⟨e,Array.mem_of_getElem? he,hu.1,hu.2,Option.some.inj h⟩
        next hn =>
          split at h <;> exact ih _ _ h
    · contradiction

theorem indexedMN_cited (entries : Array MNEntry) (fuel : ℕ) {u c : List ℕ} {z : ℤ}
    (h : indexedMN entries fuel u c = some z) :
    ∃ e ∈ entries, e.shape = u ∧ e.cycles = c ∧ e.value = z :=
  lookup_is_cited entries u c _ _ _ _ z h

/-- Only the explicitly listed nodes are checked. Nonmatching array entries never supply the
character of a different shape or cycle partition. -/
def indexedCacheOK (entries : Array MNEntry) (fuel : ℕ) : Bool :=
  entries.toList.all fun e => mnCacheNode (indexedMN entries fuel) e.shape e.cycles

theorem indexedCache_correct (entries : Array MNEntry) (fuel : ℕ)
    (h : indexedCacheOK entries fuel = true) {u c : List ℕ} {z : ℤ}
    (he : indexedMN entries fuel u c = some z) (hu : validRows u c.sum c.sum) : z = mnRows u c := by
  apply mnCache_sound (indexedMN entries fuel) _ _ _ he hu
  intro u c z hz _
  obtain ⟨e,hm,h1,h2,_⟩ := lookup_is_cited entries u c _ _ _ _ z hz
  have hc := List.all_eq_true.mp h e (by simpa using hm)
  simpa only [h1,h2] using hc

#print axioms indexedCache_correct
end KiwiLean.S0047
