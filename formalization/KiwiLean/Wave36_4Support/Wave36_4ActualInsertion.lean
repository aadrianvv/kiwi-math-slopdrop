module

public import KiwiLean.Wave36_4Support.Wave36_4Insertion
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace KiwiLean.Wave36_4

def pointLT {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i<j ∧ σ i<σ j

theorem increasing_iff_pairwise {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : List (Fin n)} :
    Increasing σ p ↔ p.Pairwise (pointLT σ) := by
  unfold Increasing
  rw [List.pairwise_map]
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.pairwise_cons,pointLT] at ⊢
    constructor
    · rintro ⟨⟨hP,hPt⟩,⟨hV,hVt⟩⟩
      exact ⟨fun x hx => ⟨hP x hx,hV x hx⟩,ih.mp ⟨hPt,hVt⟩⟩
    · rintro ⟨h,hT⟩
      obtain ⟨hPt,hVt⟩ := ih.mpr hT
      exact ⟨⟨fun x hx => (h x hx).1,hPt⟩,⟨fun x hx => (h x hx).2,hVt⟩⟩

/-- Literal insertion of a new value zero at position k; old positions
and old values are transported by different embeddings. -/
def insertMinimum {n : ℕ} (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' k).trans (Equiv.optionCongr σ)).trans (finSuccEquiv n).symm

theorem insertMinimum_at {n : ℕ} (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    insertMinimum k σ k = 0 := by
  simp [insertMinimum]

theorem insertMinimum_old {n : ℕ} (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertMinimum k σ (k.succAbove i) = (σ i).succ := by
  simp [insertMinimum]

theorem insertionRelation_actual {n : ℕ} (k : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (x y : Option (Fin n)) :
    insertionRelation (pointLT σ) (fun i => k ≤ i.castSucc) x y ↔
      pointLT (insertMinimum k σ) ((finSuccEquiv' k).symm x) ((finSuccEquiv' k).symm y) := by
  cases x <;> cases y <;>
    simp [insertionRelation,pointLT,insertMinimum_at,insertMinimum_old,
      Fin.lt_succAbove_iff_le_castSucc,Fin.succAbove_lt_succAbove_iff]

/-- At each inserted position, the literal permutation LIS gains a
point exactly when some old LIS can follow the inserted minimum. -/
theorem actual_insertion_increment {n : ℕ} (k : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (r : Fin n) (hr : FirstCandidate σ r) (hmax : ∀ i, FirstCandidate σ i → i ≤ r)
    (l : ℕ) (hl : ∃ p, IsLIS σ p ∧ p.length = l) :
    (∃ p, Increasing (insertMinimum k σ) p ∧ l < p.length) ↔ k ≤ r.castSucc := by
  obtain ⟨p,hp,hpl⟩ := hl
  have hb (t : List (Fin n)) (ht : t.Pairwise (pointLT σ)) : t.length ≤ l :=
    hpl ▸ hp.2 t (increasing_iff_pairwise.mpr ht)
  let Q (i : Fin n) := k ≤ i.castSucc
  have H := (insertion_increment_iff (pointLT σ) Q l hb).2
  have hm : 0 < l := by
    obtain ⟨t,ht⟩ := hr
    have hh := hp.2 _ ht.1
    rw [hpl] at hh
    simp only [List.length_cons] at hh
    omega
  have Htransport :
      (∃ p, Increasing (insertMinimum k σ) p ∧ l < p.length) ↔
      ∃ xs : List (Option (Fin n)), xs.Pairwise (insertionRelation (pointLT σ) Q) ∧
        l < xs.length := by
    constructor
    · rintro ⟨t,ht,hT⟩
      refine ⟨t.map (finSuccEquiv' k),?_ ,by simpa using hT⟩
      rw [List.pairwise_map]
      exact (increasing_iff_pairwise.mp ht).imp (fun {a b} hab => by
        apply (insertionRelation_actual k σ _ _).mpr
        simpa using hab)
    · rintro ⟨t,ht,hT⟩
      refine ⟨t.map (finSuccEquiv' k).symm,increasing_iff_pairwise.mpr ?_,by simpa using hT⟩
      rw [List.pairwise_map]
      exact ht.imp (fun hab => (insertionRelation_actual k σ _ _).mp hab)
  rw [Htransport,H]
  constructor
  · rintro ⟨t,ht,htl,hQ⟩
    cases t with
    | nil => simp at htl; omega
    | cons i xs =>
      have hi : FirstCandidate σ i := ⟨xs,increasing_iff_pairwise.mpr ht,fun t h =>
        htl.symm ▸ hb t (increasing_iff_pairwise.mp h)⟩
      exact (hQ i (by simp)).trans (Fin.castSucc_le_castSucc_iff.mpr (hmax i hi))
  · intro hk
    obtain ⟨xs,hR⟩ := hr
    have hx : (r::xs).length = l := (hpl ▸ hp.2 _ hR.1).antisymm (hpl ▸ hR.2 _ hp.1)
    refine ⟨r::xs,increasing_iff_pairwise.mp hR.1,hx,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hk
    · have hpos := (List.pairwise_cons.mp hR.1.1).1 _ hi
      exact hk.trans (Fin.castSucc_le_castSucc_iff.mpr hpos.le)

#print axioms actual_insertion_increment
end KiwiLean.Wave36_4
