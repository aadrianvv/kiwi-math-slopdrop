import KiwiLean.S0047.SplitAssociatorCharacter
import KiwiLean.S0047.SplitAssociatorSupport

/-! No alternating-group irreducible character formula or analytic
unitarization: positivity of the cross-character inner product bounds the
square norm of the sign-twined trace measured on the entire original group. -/
namespace KiwiLean.S0047.Assoc
open OAI.Saxl Equiv Equiv.Perm
noncomputable section
open scoped Classical

theorem irreducible_energy {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (∑ g:G,Complex.normSq (ρ.character g))=(Nat.card G:ℝ) := by
  let _ : Invertible (Nat.card G:ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have E:=Representation.char_orthonormal ρ ρ
  rw [ite_eq_left (show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl _⟩)] at E
  have H : (∑ g:G,ρ.character g*ρ.character g⁻¹)=(Nat.card G:ℂ) := by
    calc
      _ = (Nat.card G:ℂ)*((Nat.card G:ℂ)⁻¹*∑g:G,ρ.character g*ρ.character g⁻¹) := by
        rw [←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),one_mul]
      _ = _ := by rw [E,mul_one]
  have H' : (∑ g:G,((Complex.normSq (ρ.character g):ℝ):ℂ))=(Nat.card G:ℂ) := by
    refine Eq.trans ?_ H
    apply Finset.sum_congr rfl
    intro g _
    rw [←ρ.conj_char g,Complex.mul_conj]
  exact_mod_cast H'

def evenOperator {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Perm (Fin n)) V} (J : SignedInvolution ρ) :
    InvolutionOn (ρ.comp (alternatingGroup (Fin n)).subtype) where
  op:=J.op
  square:=J.square
  commute g v:=by
    change J.op (ρ (g:Perm (Fin n)) v)=ρ (g:Perm (Fin n)) (J.op v)
    have E : ((g:Perm (Fin n))).sign=1 := g.property
    rw [J.signed];simp [signC_def,E]

/-- Every sign intertwiner has L²-energy at most one with respect to the
true uniform measure, even if its normalization was algebraic rather than
unitary. The unnormalized statement is convenient for integer certificates. -/
theorem twined_energy {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm (Fin n)) V} [ρ.IsIrreducible]
    (J : SignedInvolution ρ) :
    (∑g:Perm (Fin n),Complex.normSq (traceRead J g)) ≤ (Nat.card (Perm (Fin n)):ℝ) := by
  let H:=alternatingGroup (Fin n)
  let _ : Fintype H := Subtype.fintype (fun g : Perm (Fin n) => g∈H)
  let A:=evenOperator J
  have pp := difference_energy (A.eig true).toRepresentation (A.eig false).toRepresentation
  simp_rw [A.true_difference,A.true_sum] at pp
  change (∑g:H,Complex.normSq (traceRead J (g:Perm (Fin n)))) ≤
    ∑g:H,Complex.normSq (ρ.character (g:Perm (Fin n))) at pp
  have zero (g : Perm (Fin n)) (outside : g∉H) : traceRead J g=0 := by
    have ne : g.sign≠1 := outside
    have odd : g.sign = -1 := (Int.units_eq_one_or _).resolve_left ne
    exact read_zero_by_odd_centralizer J g g (by simp [signC_def,odd]) rfl
  rw [←irreducible_energy ρ,←Fintype.sum_subtype_add_sum_subtype (fun g : Perm (Fin n) => g∈H),
    ←Fintype.sum_subtype_add_sum_subtype (fun g : Perm (Fin n) => g∈H) (fun g =>
      Complex.normSq (ρ.character g))]
  have Z : (∑g:{g : Perm (Fin n) // g∉H},Complex.normSq (traceRead J g.val))=0 := by
    apply Finset.sum_eq_zero;intro g _; rw [zero g.val g.property,map_zero]
  rw [Z,add_zero]
  have extra : 0 ≤ ∑ g:{g : Perm (Fin n) // g∉H},Complex.normSq (ρ.character g.val) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact pp.trans (le_add_of_nonneg_right extra)

/-- The weighted signed trace only sees the (usually tiny) split-class
values of the target function w. Even an enormous remaining conjugacy
class centralizer never enters the price. -/
theorem split_twined_price {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm (Fin n)) V} [ρ.IsIrreducible]
    (J : SignedInvolution ρ) (w : Perm (Fin n)→ℂ) (B : ℝ) (bp : 0≤B)
    (small : ∀g,distinctOdd (n:=n) g.cycleType → ‖w g‖≤B) :
    ‖∑g:Perm (Fin n),(traceRead J g)^2*w g‖ ≤ (Nat.card (Perm (Fin n)):ℝ)*B := by
  calc
    _ ≤ ∑g:Perm (Fin n),‖(traceRead J g)^2*w g‖ := norm_sum_le _ _
    _ ≤ ∑g:Perm (Fin n),Complex.normSq (traceRead J g)*B := by
      apply Finset.sum_le_sum;intro g _
      by_cases good : distinctOdd (n:=n) g.cycleType
      · rw [norm_mul,norm_pow,←Complex.normSq_eq_norm_sq]
        exact mul_le_mul_of_nonneg_left (small g good) (Complex.normSq_nonneg _)
      · rw [read_split_only J g good];simp
    _ ≤ _ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (twined_energy J) bp

#print axioms twined_energy
#print axioms split_twined_price
end
end KiwiLean.S0047.Assoc
