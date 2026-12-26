import KiwiLean.S0047.OneFibreSpecht
import KiwiLean.S0047.SquareSparseFibre

/-! Sparse certificate needing no nonidentity source value and only the retained
true target values. Unread target values and all nonidentity source values are
priced by the true irreducible row norms and the literal centralizers. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset OAI.Saxl
noncomputable section

def unpaid (n : ℕ) (t : Finset (Multiset ℕ)) : ℤ :=
  ∑ i ∈ reducedCycleTypes n \ t, (classSize n i:ℤ)*(centralizerFloor n (squareClass i))^2

def dimFloor (n : ℕ) (a b L : ℤ) := a^2*(b-L)+L*(n.factorial:ℤ)

private theorem cut_congr {ι : Type*} [DecidableEq ι] {t : Finset ι} {w : ι→ℕ}
    {sq : ι→ι} {y z D : ι→ℤ} (shared : ∀ i∈t, y i=z i) :
    sparseCharge t w sq y D = sparseCharge t w sq z D ∧ norm t w y=norm t w z := by
  constructor
  · unfold sparseCharge
    apply Finset.sum_congr rfl
    intro j _
    have E : (∑ i ∈ t with sq i=j, (w i:ℤ)*y i) = ∑ i ∈ t with sq i=j, (w i:ℤ)*z i :=
      Finset.sum_congr rfl fun i hi => by rw [shared i (Finset.mem_filter.mp hi).1]
    rw [E]
  · unfold norm
    exact Finset.sum_congr rfl fun i hi => by rw [shared i hi]

private theorem trueEntry {n : ℕ} {u : Multiset ℕ} {z : Multiset ℕ → ℤ}
    (hu : u ∈ reducedCycleTypes n) (nor : norm (reducedCycleTypes n) (classSize n) z = (n.factorial:ℤ)) :
    |z u| ≤ centralizerFloor n u := by
  have p := weight_mul_centralizerDen hu
  have w : 0 < classSize n u := by
    by_contra! h
    have E : classSize n u=0 := by omega
    rw [E,zero_mul] at p
    exact (Nat.factorial_ne_zero n) p.symm
  exact row_entry_abs hu w p nor

theorem true_sparse_fibres {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (tgt : Tableau n μ)
    (sc : α.transpose=α) (x y z : Multiset ℕ→ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType:ℂ)=(spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType:ℂ)=(spechtRep tgt).character g)
    (t : Finset (Multiset ℕ)) (ht : t ⊆ reducedCycleTypes n) (shared : ∀ i∈t, y i=z i) (L : ℤ)
    (floorChecks : ∀ i ∈ reducedCycleTypes n, i≠0 → classSign i = -1 ∨
        (i ∈ t ∧ L≤z i) ∨ centralizerFloor n i ≤ -L)
    (hp : sparseCharge t (classSize n) squareClass z (centralizerFloor n) < dimFloor n (x 0) (y 0) L)
    (gap : unpaid n t*((n.factorial:ℤ)-norm t (classSize n) z) <
      (dimFloor n (x 0) (y 0) L - sparseCharge t (classSize n) squareClass z (centralizerFloor n))^2) :
    ∀ p : Bool, 0 < signedMultiplicity a tgt p := by
  let _ := specht_irreducible a
  let _ := specht_irreducible tgt
  have nx : norm (reducedCycleTypes n) (classSize n) x = (n.factorial:ℤ) := by
    apply irreducible_integer_energy (spechtRep a)
    intro u hu;simpa only [cycleRep_realizes hu] using hx (cycleRep n u)
  have ny : norm (reducedCycleTypes n) (classSize n) y = (n.factorial:ℤ) := by
    apply irreducible_integer_energy (spechtRep tgt)
    intro u hu;simpa only [cycleRep_realizes hu] using hy (cycleRep n u)
  obtain ⟨ce,ee⟩ := cut_congr (w:=classSize n) (D:=centralizerFloor n) (sq:=squareClass) shared
  have e0 : (0 : Multiset ℕ) ∈ reducedCycleTypes n := by
    simpa only [Equiv.Perm.cycleType_one] using cycleType_mem (1 : Equiv.Perm (Fin n))
  have lo : ∀ i∈reducedCycleTypes n, i≠0 → x i=0 ∨ L≤y i := by
    intro i hi hne
    rcases floorChecks i hi hne with neg | ⟨hit,hl⟩ | cent
    · left
      have zc := classSign_correct (cycleRep n i)
      rw [cycleRep_realizes hi,neg] at zc
      have H := hx (cycleRep n i)
      rw [cycleRep_realizes hi,self_odd_zero a sc _ (by simpa using zc.symm)] at H
      exact_mod_cast H
    · exact Or.inr (by rwa [shared i hit])
    · have b := trueEntry hi ny
      have d := neg_abs_le (y i)
      exact Or.inr (by omega)
  have ordinary := ordinary_floor (w:=classSize n) e0 lo
  simp only [floor,classSize_empty,Nat.cast_one,one_mul,nx] at ordinary
  apply true_positive_from_two a tgt x y hx hy
  refine sparse_fibres_both (D:=centralizerFloor n) (U:=unpaid n t) (K:=dimFloor n (x 0) (y 0) L) ht ?_ ny ?_ ordinary ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact trueEntry (square_inside i (ht hi)) nx
  · apply Finset.sum_le_sum
    intro i hi
    have E := trueEntry (square_inside i (Finset.mem_sdiff.mp hi).1) nx
    have P := pow_le_pow_left₀ (abs_nonneg _) E 2
    rw [sq_abs] at P
    exact mul_le_mul_of_nonneg_left P (by positivity)
  · rwa [ce]
  · rwa [ce,ee]

#print axioms true_sparse_fibres
end
end KiwiLean.S0047.TargetSquareFibers
