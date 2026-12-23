import KiwiLean.S0047.ProjectedWordMask
import OAI.RepresentationTheory.UniversalSquare.Semigroup.SemigroupTensor

/-! Signed products with a *common* letter specialization and an arbitrary per-position
alphabet mask. The two possible appended orientations separately remain in product sign. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns
open scoped TensorProduct

def signedWords {n d : ℕ} (p : Bool) (x y : WordSpace n d) : WordSpace n (d*d) :=
  wordTensor n d d (x ⊗ₜ[ℂ] y) + flipSign ℂ p • wordTensor n d d (y ⊗ₜ[ℂ] x)

theorem signedWords_product {n k l d : ℕ} (e : Fin n ≃ Fin k ⊕ Fin l)
    (p q : Bool) (x y : WordSpace k d) (z t : WordSpace l d) :
    positionProduct e (signedWords p x y) (signedWords q z t) =
      signedWords (p == q) (positionProduct e x z) (positionProduct e y t) +
      flipSign ℂ q • signedWords (p == q) (positionProduct e x t) (positionProduct e y z) := by
  funext w
  simp only [signedWords,wordTensor_positionProduct,positionProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases p <;> cases q <;> simp [flipSign] <;> ring

def Packet {D T n : ℕ} (H : Fin (D*D) → Prop) (p : Bool) (rs ts : List ℕ) : Prop :=
  ∃ (u v : Fin n ≃ Fin rs.sum) (a : Fin n ≃ Fin ts.sum) (L : Fin T → Fin (D*D) → ℂ),
    dotProduct (wordMap L (positioned ts a (standard T)))
      (wordMask H (signedWords p (positioned rs u (standard D))
        (positioned rs v (standard D)))) ≠ 0

/-- Concatenating the source and target columns multiplicatively preserves the signed
packet certificate after the *same* coordinate mask. No disjoint-support hypothesis. -/
theorem packet_append {D T k l : ℕ} (H : Fin (D*D) → Prop) (p q : Bool) (rs ss us vs : List ℕ)
    (a : Packet (T:=T) (n:=k) H p rs us) (b : Packet (T:=T) (n:=l) H q ss vs) :
    Packet (T:=T) (n:=k+l) H (p==q) (rs++ss) (us++vs) := by
  classical
  obtain ⟨i,j,a,L,hL⟩ := a
  obtain ⟨i',j',b,M,hM⟩ := b
  let e := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).symm
  let N := standard D; let N' := standard T
  let x := positioned rs i N; let y := positioned rs j N
  let z := positioned ss i' N; let t := positioned ss j' N
  let s := positioned us a N'; let u := positioned vs b N'
  let A := wordMask H (signedWords p x y); let B := wordMask H (signedWords q z t)
  obtain ⟨K,ht,ht'⟩ := wordMap_common_two s A u B ⟨L,hL⟩ ⟨M,hM⟩
  have hn : dotProduct (wordMap K (positionProduct e s u)) (positionProduct e A B) ≠ 0 := by
    rw [wordMap_positionProduct,positionProduct_pair]; exact mul_ne_zero ht ht'
  have hv : positionProduct e A B =
      wordMask H (signedWords (p==q) (positionProduct e x z) (positionProduct e y t)) +
      flipSign ℂ q • wordMask H (signedWords (p==q) (positionProduct e x t) (positionProduct e y z)) := by
    change positionProduct e (wordMask H _) (wordMask H _) = _
    rw [←wordMask_split,signedWords_product,map_add,map_smul]
  rw [hv,dotProduct_add,dotProduct_smul] at hn
  obtain ⟨c,hc⟩ := positioned_append us vs a b N'
  obtain ⟨xz,hxz⟩ := positioned_append rs ss i i' N
  obtain ⟨yt,hyt⟩ := positioned_append rs ss j j' N
  obtain ⟨xt,hxt⟩ := positioned_append rs ss i j' N
  obtain ⟨yz,hyz⟩ := positioned_append rs ss j i' N
  by_contra hn'
  unfold Packet at hn'
  push Not at hn'
  have h₁ := hn' xz yt c K
  have h₂ := hn' xt yz c K
  rw [show standard D = N from rfl,show standard T = N' from rfl,hc,hxz,hyt] at h₁
  rw [show standard D = N from rfl,show standard T = N' from rfl,hc,hxt,hyz] at h₂
  exact hn (by rw [h₁,h₂,smul_zero,add_zero])

#print axioms signedWords_product
#print axioms packet_append
end
end KiwiLean.S0047.Contraction
