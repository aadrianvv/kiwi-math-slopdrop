import KiwiLean.R007.ExactSeedSmoothing

/-! No boundary-density or independence assumption is needed to move a
whole family of barriers on the *uniform partition of the specified size*.
Two embeddings of the exact smaller-size partition space place t copies
at height one in opposite wings. Their entire loss is the missing
partition count p(n)-p(n-t), not one loss for each of the tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem positive_side {m : ℕ} (hm : 0 < m) (u : atArea m) : 0 < u.val.d := by
  rcases u with ⟨⟨d,v⟩,h⟩
  change sizeOfArrays d v = m at h
  change 0 < d
  cases d
  · simp [sizeOfArrays,arrayMass] at h
    omega
  · omega

def lift {m : ℕ} (hm : 0 < m) (t : ℕ) (j : Fin (t+1)) (u : atArea m) : atArea (m+t) :=
  ⟨⟨u.val.d,place (positive_side hm u) u.val.counts t j⟩,
    (place_area _ _ _ _).trans (congrArg (·+t) u.property)⟩

def strip (t : ℕ) (j : Fin (t+1)) (u : DurfeeCode) : DurfeeCode :=
  if h : 0 < u.d then ⟨u.d,dec ⟨0,h⟩ (t-j.val) u.counts.1, dec ⟨0,h⟩ j.val u.counts.2⟩ else u

theorem strip_lift {m : ℕ} (hm : 0 < m) (t : ℕ) (j : Fin (t+1)) (u : atArea m) :
    strip t j (lift hm t j u).val = u.val := by
  unfold strip
  rw [dite_eq_left (show 0 < (lift hm t j u).val.d from positive_side hm u)]
  simp only [lift,place,dec_inc]

theorem lift_inj {m : ℕ} (hm : 0 < m) (t : ℕ) (j : Fin (t+1)) :
    Function.Injective (lift hm t j) := by
  intro u v e
  apply Subtype.ext
  rw [←strip_lift hm t j u,←strip_lift hm t j v,e]

/-- Comparison from two injections. Does not require the underlying
subsets to be independent or equipotent. -/
theorem transfer_count {A N : Type*} [Finite A] [Finite N]
    (f g : A → N) (hf : Function.Injective f) (hg : Function.Injective g)
    (P Q : N → Prop) (h : ∀u, P (f u) → Q (g u)) :
    Nat.card {u // P u} + Nat.card A ≤ Nat.card {u // Q u} + Nat.card N := by
  classical
  let L : ({u // P u} ⊕ A) → ({u // Q u} ⊕ N) :=
    Sum.elim (fun p => Sum.inr p.val) (fun u => if q : P (f u) then Sum.inl ⟨g u,h u q⟩ else Sum.inr (f u))
  have hi : Function.Injective L := by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj he))
    · by_cases yy : P (f y)
      · simp [L,yy] at he
      · have E : x.val = f y := by simpa [L,yy] using he
        exact (yy (E ▸ x.property)).elim
    · by_cases xx : P (f x)
      · simp [L,xx] at he
      · have E : f x = y.val := by simpa [L,xx] using he
        exact (xx (E ▸ y.property)).elim
    · by_cases xx : P (f x) <;> by_cases yy : P (f y)
      · have E : g x = g y := by simpa [L,xx,yy,Subtype.ext_iff] using he
        exact congrArg Sum.inr (hg E)
      · simp [L,xx,yy] at he
      · simp [L,xx,yy] at he
      · have E : f x = f y := by simpa [L,xx,yy] using he
        exact congrArg Sum.inr (hf E)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective L hi

theorem global_barrier_count {m : ℕ} (hm : 0 < m) (t : ℕ) (b c : ℕ → ℕ)
    (b0 : b 0 = 0) (c0 : c 0 = 0) (hc : ∀k,c k ≤ b k+2*t) :
    Nat.card {u : atArea (m+t) // gapTests b u.val} + Nat.card (Nat.Partition m) ≤
      Nat.card {u : atArea (m+t) // gapTests c u.val} + Nat.card (Nat.Partition (m+t)) := by
  classical
  let : Finite (atArea m) := finite_atArea m
  let : Finite (atArea (m+t)) := finite_atArea (m+t)
  rw [Nat.card_congr (codesAtSize m),Nat.card_congr (codesAtSize (m+t))]
  apply transfer_count (lift hm t 0) (lift hm t (Fin.last t)) (lift_inj ..) (lift_inj ..)
  intro u H
  have hh := (pass_iff (positive_side hm u) u.val.counts b b0 t (0:Fin (t+1))).mp H
  apply (pass_iff (positive_side hm u) u.val.counts c c0 t (Fin.last t)).mpr
  have hD := deficit_shift u.val.counts t (2*t) (b:=b) (c:=c) (fun k _ => hc k)
  simp only [Fin.val_zero,mul_zero,Nat.le_zero] at hh
  simpa only [hh,zero_add,Fin.val_last] using hD

#print axioms global_barrier_count
end KiwiLean.R007.Switch.Seed
