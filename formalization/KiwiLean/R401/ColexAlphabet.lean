module

public import KiwiLean.R401.ColexMacaulay

@[expose] public section

/-!
# R401 §§2, 5: independence of a sufficiently large colex alphabet

Adding larger letters adds no term before a term that already uses
only the smaller alphabet: its largest factor would be larger. This
preserves colex position and all finite initial prefixes that fit.
Divisors of such a prefix still use only smaller letters, so the
shadow cardinalities defining b_r(M) are stable.

In particular, an actual finite alphabet can be chosen before the
pencil argument; no statement about an unbounded list is required
inside the algebraic construction.
-/

namespace KiwiLean.R401.ColexAlphabet

open ColexShadow Monomial

noncomputable section

variable {v w k r D : ℕ}

/-- Include the first v+1 letters as the smallest letters of the
larger alphabet. -/
def widen (vw : v ≤ w) (p : Monomial v k) : Monomial w k :=
  ⟨toLex (fun i => Fin.castLE (Nat.succ_le_succ vw) (p.factor i)),
    fun _ _ hij => p.factor_antitone hij⟩

@[simp] theorem factor_widen (vw : v ≤ w) (p : Monomial v k) (i : Fin k) :
    (widen vw p).factor i = Fin.castLE (Nat.succ_le_succ vw) (p.factor i) := rfl

theorem widen_strictMono (vw : v ≤ w) : StrictMono (@widen v w k vw) := by
  intro a b ab
  obtain ⟨i,before,atI⟩ := lt_iff_first_difference.mp ab
  exact lt_iff_first_difference.mpr ⟨i,fun j hj => congrArg (Fin.castLE (Nat.succ_le_succ vw)) (before j hj),atI⟩

/-- Widening packaged as an embedding for finite-set maps. -/
def widenEmbedding (vw : v ≤ w) (k : ℕ) : Monomial v k ↪ Monomial w k :=
  ⟨widen vw,(widen_strictMono vw).injective⟩

/-- Restrict a monomial whose factors are all already in the
smaller alphabet. -/
def narrow (q : Monomial w k) (small : ∀ i, (q.factor i).val < v+1) : Monomial v k :=
  ⟨toLex (fun i => ⟨(q.factor i).val,small i⟩), fun _ _ hij => q.factor_antitone hij⟩

theorem widen_narrow (vw : v ≤ w) (q : Monomial w k) (small : ∀ i, (q.factor i).val < v+1) :
    widen vw (narrow q small) = q := by
  apply Monomial.ext
  intro i
  apply Fin.ext
  rfl

/-- All terms below a widened term use only the smaller letters.
Compare the largest factor before the tail of the sorted list. -/
theorem small_of_le_widen (vw : v ≤ w) {p : Monomial v k} {q : Monomial w k}
    (before : q ≤ widen vw p) :
    ∀ i : Fin k, (q.factor i).val < v+1 := by
  cases k with
  | zero => intro i; exact i.elim0
  | succ k =>
    intro i
    have first : q.top ≤ (widen vw p).top := by
      rcases lt_or_eq_of_le before with lt | eq
      · exact top_le_of_lt lt
      · rw [eq]
    have bound := (q.factor_antitone (Fin.zero_le i)).trans first
    change (q.factor i).val ≤ (p.factor 0).val at bound
    exact bound.trans_lt (p.factor 0).isLt

/-- The count of predecessors, and hence the exact colex position,
does not depend on unused trailing letters. -/
theorem position_widen (vw : v ≤ w) (p : Monomial v k) : position (widen vw p) = position p := by
  classical
  let f : {q : Monomial v k // q < p} → {q : Monomial w k // q < widen vw p} :=
    fun q => ⟨widen vw q.val,(widen_strictMono vw) q.property⟩
  have inj : Function.Injective f := by
    intro a b same
    apply Subtype.ext
    exact (widen_strictMono vw).injective (congrArg Subtype.val same)
  have onto : Function.Surjective f := by
    intro a
    let q := narrow a.val (small_of_le_widen vw a.property.le)
    have eq : widen vw q = a.val := widen_narrow vw _ _
    have before : q < p := (widen_strictMono vw).lt_iff_lt.mp (eq.symm ▸ a.property)
    exact ⟨⟨q,before⟩,Subtype.ext eq⟩
  rw [← card_below,← card_below]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

/-- A prefix of length M that fits in the smaller alphabet is
literally carried to the larger alphabet's prefix of length M. -/
theorem map_initialPrefix (vw : v ≤ w) {M : ℕ}
    (room : M ≤ Fintype.card (Monomial v k)) :
    (initialPrefix v k M).map (widenEmbedding vw k) = initialPrefix w k M := by
  have largeRoom : M ≤ Fintype.card (Monomial w k) :=
    room.trans (Fintype.card_le_of_injective (widen vw) (widen_strictMono vw).injective)
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    change widen vw p ∈ initialPrefix w k M
    rw [mem_initialPrefix,position_widen]
    exact (mem_initialPrefix p).mp hp
  · rw [Finset.card_map,card_initialPrefix room,card_initialPrefix largeRoom]

theorem factorDivides_widen_iff (vw : v ≤ w) (p : Monomial v r) (T : Monomial v D) :
    FactorDivides (widen vw p) (widen vw T) ↔ FactorDivides p T := by
  constructor
  · rintro ⟨e,mono,same⟩
    exact ⟨e,mono,fun i => Fin.castLE_injective (Nat.succ_le_succ vw) (same i)⟩
  · rintro ⟨e,mono,same⟩
    exact ⟨e,mono,fun i => congrArg (Fin.castLE (Nat.succ_le_succ vw)) (same i)⟩

/-- The shadow of a widened family is exactly the widened shadow.
This holds even for arbitrary finite families: every letter of a
divisor occurs in an image monomial. -/
theorem map_lowerShadowFinset (vw : v ≤ w) (A : Finset (Monomial v D)) (r : ℕ) :
    (lowerShadowFinset r A).map (widenEmbedding vw r) =
      lowerShadowFinset r (A.map (widenEmbedding vw D)) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨T,hT,div⟩ := (mem_lowerShadowFinset A p).mp hp
    exact (mem_lowerShadowFinset _ _).mpr ⟨widen vw T,
      Finset.mem_map.mpr ⟨T,hT,rfl⟩,(factorDivides_widen_iff vw p T).mpr div⟩
  · intro hq
    obtain ⟨wideT,hT,div⟩ := (mem_lowerShadowFinset _ q).mp hq
    obtain ⟨T,hSmall,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨e,mono,same⟩ := div
    have small : ∀ i, (q.factor i).val < v+1 := by
      intro i
      rw [same i]
      exact (T.factor (e i)).isLt
    let p := narrow q small
    have peq : widen vw p = q := widen_narrow vw q small
    have wideDiv : FactorDivides (widen vw p) (widen vw T) := by
      rw [peq]
      exact ⟨e,mono,same⟩
    exact Finset.mem_map.mpr ⟨p,(mem_lowerShadowFinset _ _).mpr
      ⟨T,hSmall,(factorDivides_widen_iff vw p T).mp wideDiv⟩,peq⟩

/-- The numerical b_r(M) is independent of the choice of any finite
alphabet large enough to hold the first M monomials. -/
theorem shadow_card_initialPrefix_stable (vw : v ≤ w) {M : ℕ}
    (room : M ≤ Fintype.card (Monomial v D)) (r : ℕ) :
    (lowerShadowFinset r (initialPrefix v D M)).card =
      (lowerShadowFinset r (initialPrefix w D M)).card := by
  rw [← map_initialPrefix vw room,← map_lowerShadowFinset vw (initialPrefix v D M) r,
    Finset.card_map]

end

end KiwiLean.R401.ColexAlphabet
