import KiwiLean.S0047.ProjectedContraction
import KiwiLean.S0047.ProjectedPacketProduct
/-! Realization of the packet certificate as true Specht occurrence in the compressed
exchange eigenspace; source and target alphabet bounds are independent. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns
open scoped TensorProduct

lemma letterLift_star {n d e : ℕ} (f : Fin d → Fin e) (x : WordSpace n d) :
    star (letterLift f x) = letterLift f (star x) := by
  classical
  funext w
  change star (∑ a : Fin n → Fin d, x a * ∏ i, (if f (a i) = w i then (1:ℂ) else 0)) = _
  rw [star_sum]
  change (∑ a : Fin n → Fin d, star (x a * ∏ i, (if f (a i) = w i then (1:ℂ) else 0))) =
    ∑ a : Fin n → Fin d, star (x a) * ∏ i, (if f (a i) = w i then (1:ℂ) else 0)
  apply Finset.sum_congr rfl
  intro a _
  simp [star_mul',star_prod]

def maskAlphabet {n d D : ℕ} (h : d ≤ D) (H : Fin (D*D) → Prop) :
    Representation.IntertwiningMap (wordRep n (d*d)) (wordRep n (D*D)) :=
  (wordMask H).comp (letterLift (pairLetterMap (Fin.castLE h) (Fin.castLE h)))

lemma maskAlphabet_star {n d D : ℕ} (h : d ≤ D) (H : Fin (D*D) → Prop) (x : WordSpace n (d*d)) :
    star (maskAlphabet h H x) = maskAlphabet h H (star x) :=
  (wordMask_star H _).trans (congrArg (wordMask H) (letterLift_star _ x))

lemma lifted_signedPair {n D : ℕ} {α : YoungDiagram} (h : α.colLen 0 ≤ D) (H : Fin (D*D) → Prop)
    (u v : Tableau n α) (p : Bool) :
    maskAlphabet h H (signedPair p u v) = wordMask H (signedWords p
      (letterLift (Fin.castLE h) (polytabloid u)) (letterLift (Fin.castLE h) (polytabloid v))) := by
  change wordMask H (letterLift _ (signedPair p u v)) = _
  congr 1
  simp only [signedPair,rawPair,map_add,map_smul,letterLift_wordTensor,signedWords]

private lemma compressed_target_transport {n e : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (t s : Tableau n μ) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e)) :
    CompressedOccurrence a t p A ↔ CompressedOccurrence a s p A := by
  let V := (compressedMap a p A).range
  let Occ (S : Subrepresentation (wordRep n (μ.colLen 0))) := ∃ f : Representation.IntertwiningMap S.toRepresentation V.toRepresentation, f ≠ 0
  change Occ (spechtSub t) ↔ Occ (spechtSub s)
  rw [spechtSub_tableau_independent t s]

theorem compressed_iff_packet {n D T : ℕ} (H : Fin (D*D) → Prop) (p : Bool) (rs ts : List ℕ)
    (a : Tableau n (columnShape rs)) (t : Tableau n (columnShape ts))
    (ha : (columnShape rs).colLen 0 ≤ D) (ht : (columnShape ts).colLen 0 ≤ T) :
    CompressedOccurrence a t p (maskAlphabet ha H) ↔ Packet (n:=n) (T:=T) H p rs ts := by
  classical
  constructor
  · intro hs
    obtain ⟨u,v,L,hL⟩ := (compressed_iff_contraction a t p _ (maskAlphabet_star ha H)).mp hs
    obtain ⟨i,hi⟩ := tableau_positioned rs u ha
    obtain ⟨j,hj⟩ := tableau_positioned rs v ha
    obtain ⟨k,hk⟩ := tableau_positioned ts t ht
    let K : Fin T → Fin (D*D) → ℂ := Function.extend (Fin.castLE ht) L 0
    refine ⟨i,j,k,K,?_⟩
    rw [hi,hj,hk,←lifted_signedPair,wordMap_letterLift]
    simpa only [K,(Fin.castLE_injective ht).extend_apply] using hL
  · rintro ⟨i,j,k,K,hK⟩
    let t' := k.trans (standardTableau ts)
    apply (compressed_target_transport a t t' p _).mpr
    apply (compressed_iff_contraction a t' p _ (maskAlphabet_star ha H)).mpr
    refine ⟨i.trans (standardTableau rs),j.trans (standardTableau rs),fun x y => K (Fin.castLE ht x) y,?_⟩
    rw [positioned_standard rs i ha,positioned_standard rs j ha,positioned_standard ts k ht,
      ←lifted_signedPair,wordMap_letterLift] at hK
    exact hK

/-- True projected signed Specht semigroup with an arbitrary mask. The target alphabet is
internally enlarged as needed, so no artificial target-height bound is imposed. -/
theorem compressed_signed_semigroup {k l D : ℕ} (H : Fin (D*D) → Prop) (p q : Bool)
    (rs ss us vs : List ℕ) (a : Tableau k (columnShape rs)) (b : Tableau l (columnShape ss))
    (t : Tableau k (columnShape us)) (s : Tableau l (columnShape vs))
    (ab : Tableau (k+l) (columnShape (rs++ss))) (ts : Tableau (k+l) (columnShape (us++vs)))
    (ha : (columnShape rs).colLen 0 ≤ D) (hb : (columnShape ss).colLen 0 ≤ D)
    (hab : (columnShape (rs++ss)).colLen 0 ≤ D)
    (h₁ : CompressedOccurrence a t p (maskAlphabet ha H))
    (h₂ : CompressedOccurrence b s q (maskAlphabet hb H)) :
    CompressedOccurrence ab ts (p==q) (maskAlphabet hab H) := by
  let T := max ((columnShape us).colLen 0) (max ((columnShape vs).colLen 0) ((columnShape (us++vs)).colLen 0))
  apply (compressed_iff_packet (T:=T) H _ _ _ ab ts hab (by dsimp [T]; omega)).mpr
  apply packet_append H p q rs ss us vs
  · exact (compressed_iff_packet (T:=T) H p rs us a t ha (by dsimp [T]; omega)).mp h₁
  · exact (compressed_iff_packet (T:=T) H q ss vs b s hb (by dsimp [T]; omega)).mp h₂

#print axioms compressed_iff_packet
#print axioms compressed_signed_semigroup
end
end KiwiLean.S0047.Contraction
