import KiwiLean.P5d.HaarTransform
import KiwiLean.P5d.WordScore
import KiwiLean.P5d.DiscreteBlocks

/-! A dyadic sample and its following increment depend on at most
one coefficient per level and the single constant coefficient. -/
namespace KiwiLean.P5d.Haar
open Finset
noncomputable section

variable {m d : ℕ}

def support : ∀ {m : ℕ}, Idx m → Finset (Idx m)
  | 0, _ => univ
  | _+1, i => insert (odd (parent i)) ((support (parent i)).image even)

theorem support_size (i : Idx m) : (support i).card ≤ m+1 := by
  induction m with
  | zero => simp [support,Idx]
  | succ m ih =>
    rw [support]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (ih _)))

def partialSum (w : Row m (VectorD d)) (i : ℕ) :=
  walk (extendWord (synth w)) i

theorem partial_succ (w : Row m (VectorD d)) {i : ℕ} (hi : i < 2^m) :
    partialSum w (i+1) = partialSum w i + synth w ⟨i,hi⟩ := by
  simp only [partialSum,walk,sum_range_succ,extendWord,dite_eq_left hi]

theorem partial_pair (w : Row (m+1) (VectorD d)) {i : ℕ} (hi : i ≤ 2^m) :
    partialSum w (2*i) = (2 * (Real.sqrt 2)⁻¹) •
      partialSum (fun j : Idx m ↦ w (even j)) i := by
  induction i with
  | zero => simp [partialSum,walk]
  | succ i ih =>
    have hp : i < 2^m := hi
    let j : Idx m := ⟨i,hp⟩
    rw [show 2*(i+1) = (2*i+1)+1 by omega,
      partial_succ w (show 2*i+1 < 2^(m+1) from (odd j).isLt),
      partial_succ w (show 2*i < 2^(m+1) from (even j).isLt),ih hp.le,
      partial_succ (m := m) _ hp]
    let v := fun j : Idx m ↦ w (even j)
    let r := (Real.sqrt 2)⁻¹
    change (2*r) • partialSum v i + synth w (even j) + synth w (odd j) =
      (2*r) • (partialSum v i + synth v j)
    rw [synth_even,synth_odd]
    change (2*r) • partialSum v i + r • (synth v j + w (odd j)) +
      r • (synth v j - w (odd j)) = _
    rw [smul_add,smul_add,smul_sub,two_mul,add_smul,add_smul]
    abel

theorem partial_local (i : Idx m) (w v : Row m (VectorD d))
    (h : ∀ j ∈ support i, w j = v j) :
    partialSum w i.val = partialSum v i.val ∧ synth w i = synth v i := by
  induction m with
  | zero =>
    have he : w = v := funext (fun j ↦ h j (by simp [support]))
    exact he ▸ ⟨rfl,rfl⟩
  | succ m ih =>
    let j := parent i
    have hh : w (odd j) = v (odd j) := h _ (by rw [support]; exact mem_insert_self _ _)
    have hl (k : Idx m) (hk : k ∈ support j) : w (even k) = v (even k) := by
      apply h
      rw [support]
      exact mem_insert_of_mem (mem_image_of_mem even hk)
    obtain ⟨h₁,h₂⟩ := ih j (fun k ↦ w (even k)) (fun k ↦ v (even k)) hl
    have hp : partialSum w (2*j.val) = partialSum v (2*j.val) := by
      rw [partial_pair w j.isLt.le,partial_pair v j.isLt.le,h₁]
    have he : synth w (even j) = synth v (even j) := by rw [synth_even,synth_even,h₂,hh]
    have ho : synth w (odd j) = synth v (odd j) := by rw [synth_odd,synth_odd,h₂,hh]
    rcases (show i = even j ∨ i = odd j from parity i) with h'|h'
    · rw [h']
      exact ⟨hp,he⟩
    · rw [h']
      refine ⟨?_,ho⟩
      change partialSum w (2*j.val+1) = partialSum v (2*j.val+1)
      have hj : 2*j.val < 2^(m+1) := (even j).isLt
      rw [partial_succ w hj,partial_succ v hj,hp]
      exact congrArg (partialSum v (2*j.val) + ·) he

#print axioms support_size
#print axioms partial_local
end
end KiwiLean.P5d.Haar
