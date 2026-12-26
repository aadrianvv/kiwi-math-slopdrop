import KiwiLean.S0047.FiniteCornerBranch

/-! The sign coefficient on the point stabilizer splits into two
adjacent hooks. On a self-conjugate source the ordinary part counts
predecessors and the flip part is a sum of twisted indicators. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def splitClass {n : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool) : classFunctions n := by
  let ρ := spechtRep a
  refine ⟨fun g => (2:ℂ)⁻¹*(ρ.character g ^2+flipSign ℂ p*ρ.character (g^2)),?_⟩
  intro g j eq
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq eq)
  have e : (k*g*k⁻¹)^2=k*g^2*k⁻¹ := by simp [pow_two,mul_assoc]
  simp only [e,Representation.char_conj]

lemma split_coeff {n : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool) (q : Nat.Partition n) :
    charFunctional (spechtCharacter q).val (splitClass a p).val =
      (signedMultiplicity a (partitionTableau q) p : ℂ) := by
  let : Invertible (Nat.card (PermN n):ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (signedSquare_intertwining_rank (V:=Specht a) (W:=Specht (partitionTableau q))
    (spechtRep a) (spechtRep (partitionTableau q)) p).symm

lemma block_point {n : ℕ} (f : PermN (n+1) → ℂ) :
    weightedBlock (show 1 ≤ n+1 by omega) f =
      chiAvg (fun g : PermN n => f (oneBlock n g) * signC g) := by
  let : Unique (PermN 1) := uniqueOfSubsingleton 1
  change chiAvg (fun u : PermN n × PermN 1 =>
    f (block (show 1 ≤ n+1 by omega) u)*signC u.1) = _
  unfold chiAvg
  rw [Nat.card_prod,(show Nat.card (PermN 1) = 1 from Nat.card_unique),mul_one,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rfl

lemma point_pieri {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α) (p : Bool)
    (hn : 1 < n+1) :
    chiAvg (fun g : PermN n => (splitClass a p).val (oneBlock n g) * signC g) =
      (signedMultiplicity a (partitionTableau (conjugateHook _ 1 hn)) p : ℂ) +
      (signedMultiplicity a (partitionTableau (conjugateHook _ 0 (by omega))) p : ℂ) := by
  rw [←block_point,class_pieri (exact_hook_irrep hn)]
  simp only [pieriDual,one_ne_zero,ite_false,LinearMap.add_apply,hookCoeff,split_coeff]

lemma point_sign {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α) (ha : α.transpose = α)
    (g : PermN n) :
    (spechtRep a).character (oneBlock n g)*signC g = (spechtRep a).character (oneBlock n g) := by
  have E := char_specht_transpose a (oneBlock n g)
  rw [specht_char_shape ha (transposeTableau a) a] at E
  have B : signC (oneBlock n g) = signC g := by
    change signC (block (show 1 ≤ n+1 by omega) (g,1)) = _
    rw [sign_block]
    simp
  rw [B] at E
  exact (mul_comm ..).trans E.symm

def contribution {n : ℕ} (p : Bool) (b : Nat.Partition n) :=
  (1:ℂ) + flipSign ℂ p * indicator (partitionTableau b) true

set_option maxHeartbeats 600000 in
lemma point_sum {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α) (ha : α.transpose = α) (p : Bool) :
    (2:ℂ) * chiAvg (fun g : PermN n => (splitClass a p).val (oneBlock n g)*signC g) =
    ∑ b : Nat.Partition n, if partitionDiagram b ≤ α then contribution p b else 0 := by
  let F := (spechtRep a).character
  let X (b : Nat.Partition n) (g : PermN n) :=
    F (oneBlock n g) * (spechtCharacter b).val g⁻¹ +
    flipSign ℂ p * ((spechtCharacter b).val (g^2)*lineWeight true g)
  have T (b : Nat.Partition n) (hb : partitionDiagram b ≤ α) : chiAvg (X b) = contribution p b := by
    have H := branch_coeff a b
    rw [ite_eq_left hb] at H
    change chiAvg (fun g => F (oneBlock n g)*(spechtCharacter b).val g⁻¹) = 1 at H
    unfold contribution
    rw [←H]
    unfold X indicator chiAvg
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    change _ = _ + flipSign ℂ p * ((Nat.card (PermN n):ℂ)⁻¹ *
      ∑ g, (spechtCharacter b).val (g^2)*lineWeight true g)
    ring
  rw [←avg_scale]
  calc
    _ = chiAvg (fun g : PermN n =>
        ∑ b : Nat.Partition n, if partitionDiagram b ≤ α then X b g else 0) := by
      apply congrArg chiAvg
      funext g
      have A : F (oneBlock n g)*signC g = F (oneBlock n g) := point_sign a ha g
      have B : F (oneBlock n g) = ∑ b : Nat.Partition n,
          if partitionDiagram b ≤ α then (spechtCharacter b).val g⁻¹ else 0 := by
        rw [←branch_expansion a g⁻¹,map_inv,←specht_inv]
      have C : F (oneBlock n g ^ 2) = ∑ b : Nat.Partition n,
          if partitionDiagram b ≤ α then (spechtCharacter b).val (g^2) else 0 := by
        rw [←branch_expansion a (g^2),map_pow]
      change (2:ℂ)*((2:ℂ)⁻¹*(F (oneBlock n g)^2 + flipSign ℂ p*F (oneBlock n g ^ 2))*signC g) = _
      calc
        _ = F (oneBlock n g)*F (oneBlock n g) + flipSign ℂ p*(F (oneBlock n g ^ 2)*signC g) := by
          linear_combination F (oneBlock n g) * A
        _ = _ := by
          nth_rw 2 [B]
          rw [C,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
          apply sum_congr rfl
          intro b _
          by_cases h : partitionDiagram b ≤ α <;> simp [h,X,lineWeight]
    _ = _ := by
      rw [avg_sum (fun b g => if partitionDiagram b ≤ α then X b g else 0)]
      apply sum_congr rfl
      intro b _
      by_cases h : partitionDiagram b ≤ α
      · simp only [ite_eq_left h,T b h]
      simp [h,chiAvg]

#print axioms point_sum
end
end KiwiLean.S0047.CriticalHook
