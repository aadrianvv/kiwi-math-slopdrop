module

public import KiwiLean.P3aRepresentations
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Ordered-count multipliers from residue dilation and disjoint translates. -/

@[expose] public section
namespace KiwiLean.P3a

open Finset
variable {ι : Type*} [Fintype ι]

private def score (w x : ι → ℕ) : ℕ := ∑ i, w i * x i

private theorem score_add (w x y : ι → ℕ) :
    score w (fun i => x i + y i) = score w x + score w y := by
  simp only [score, mul_add, sum_add_distrib]

private theorem score_scale (w x : ι → ℕ) (q : ℕ) :
    score w (fun i => q * x i) = q * score w x := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Dilation by a positive q followed by adjoining all lower residue digits. -/
def residueDilation (q : ℕ) (A : Set ℕ) : Set ℕ := {x | x / q ∈ A}

theorem mem_residueDilation_iff {q x : ℕ} {A : Set ℕ} (hq : 0 < q) :
    x ∈ residueDilation q A ↔ ∃ a ∈ A, ∃ r : Fin q, q * a + r.val = x := by
  constructor
  · intro hx
    exact ⟨x/q, hx, ⟨x%q, Nat.mod_lt x hq⟩, Nat.div_add_mod x q⟩
  · rintro ⟨a, ha, r, rfl⟩
    change (q * a + r.val) / q ∈ A
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    exact ha

section Dilation
variable [DecidableEq ι]

private abbrev OffUnit (u : ι) := {i : ι // i ≠ u}

private def fillDigit {q : ℕ} (u : ι) (r : OffUnit u → Fin q) (z : ℕ) (i : ι) : ℕ :=
  if h : i = u then z else (r ⟨i, h⟩).val

private def residueWeight {q : ℕ} (w : ι → ℕ) (u : ι) (r : OffUnit u → Fin q) : ℕ :=
  score w (fillDigit u r 0)

private theorem score_fillDigit {q : ℕ} {w : ι → ℕ} {u : ι} (hu : w u = 1)
    (r : OffUnit u → Fin q) (z : ℕ) :
    score w (fillDigit u r z) = z + residueWeight w u r := by
  have he : fillDigit u r z = fun i => (if i = u then z else 0) + fillDigit u r 0 i := by
    funext i
    by_cases hi : i = u <;> simp [fillDigit, hi]
  rw [he, score_add, residueWeight]
  congr 1
  simp only [score, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hu, one_mul]

private theorem residueWeight_le {q : ℕ} (w : ι → ℕ) (u : ι) (r : OffUnit u → Fin q) :
    residueWeight w u r ≤ q * ∑ i, w i := by
  rw [residueWeight, score, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.mul_comm q]
  apply Nat.mul_le_mul_left
  by_cases h : i = u
  · simp [fillDigit, h]
  · simpa only [fillDigit, dite_eq_right h] using (r ⟨i,h⟩).isLt.le

private def fromResidue {q : ℕ} {w : ι → ℕ} {A : Set ℕ} {u : ι} {n : ℕ}
    (hq : 0 < q) (hu : w u = 1) (hn : q * (∑ i, w i) ≤ n)
    (p : Σ r : OffUnit u → Fin q, Rep w A ((n - residueWeight w u r) / q)) :
    Rep w (residueDilation q A) n := by
  let D := residueWeight w u p.1
  let z := (n - D) % q
  let f := fillDigit u p.1 z
  have hf (i : ι) : f i < q := by
    by_cases hi : i = u
    · simpa only [f, fillDigit, dite_eq_left hi] using Nat.mod_lt (n-D) hq
    · simpa only [f, fillDigit, dite_eq_right hi] using (p.1 ⟨i, hi⟩).isLt
  refine ⟨fun i => q * p.2.val i + f i, ?_, ?_⟩
  · intro i
    change (q * p.2.val i + f i) / q ∈ A
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (hf i), Nat.add_zero]
    exact p.2.property.1 i
  · have hD : D ≤ n := (residueWeight_le _ _ _).trans hn
    change score w (fun i => q * p.2.val i + f i) = n
    rw [score_add, score_scale, show score w p.2.val = (n-D)/q from p.2.property.2,
      show score w f = z + D from score_fillDigit hu _ _]
    change q * ((n-D)/q) + ((n-D)%q + D) = n
    rw [← Nat.add_assoc, Nat.div_add_mod, Nat.sub_add_cancel hD]

private theorem fromResidue_injective {q : ℕ} {w : ι → ℕ} {A : Set ℕ} {u : ι} {n : ℕ}
    (hq : 0 < q) (hu : w u = 1) (hn : q * (∑ i, w i) ≤ n) :
    Function.Injective (fromResidue (A := A) hq hu hn) := by
  rintro ⟨r, x⟩ ⟨s, y⟩ he
  have hr : r = s := by
    funext i
    apply Fin.ext
    have h := congrArg (fun a : Rep w (residueDilation q A) n => a.val i.val % q) he
    simpa only [fromResidue, fillDigit, dite_eq_right i.property, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (r i).isLt, Nat.mod_eq_of_lt (s i).isLt] using h
  subst s
  congr 1
  apply Subtype.ext
  funext i
  have h := congrArg (fun a : Rep w (residueDilation q A) n => a.val i) he
  change q * x.val i + _ = q * y.val i + _ at h
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)

private theorem fromResidue_surjective {q : ℕ} {w : ι → ℕ} {A : Set ℕ} {u : ι} {n : ℕ}
    (hq : 0 < q) (hu : w u = 1) (hn : q * (∑ i, w i) ≤ n) :
    Function.Surjective (fromResidue (A := A) hq hu hn) := by
  intro a
  let r (i : OffUnit u) : Fin q := ⟨a.val i.val % q, Nat.mod_lt _ hq⟩
  let b (i : ι) := a.val i / q
  let D := residueWeight w u r
  let z := a.val u % q
  have hf (i : ι) : fillDigit u r z i = a.val i % q := by
    by_cases hi : i = u <;> simp [fillDigit, hi, r, z]
  have ha : a.val = fun i => q * b i + fillDigit u r z i := by
    funext i
    rw [hf]
    exact (Nat.div_add_mod _ _).symm
  have hsum : q * score w b + (z + D) = n := by
    have hs : score w a.val = n := a.property.2
    rw [ha, score_add, score_scale, score_fillDigit hu] at hs
    exact hs
  have hsub : n - D = q * score w b + z := by omega
  have hz : z < q := Nat.mod_lt _ hq
  have hquot : (n-D)/q = score w b := by
    rw [hsub, Nat.mul_add_div hq, Nat.div_eq_of_lt hz, Nat.add_zero]
  let hb : Rep w A ((n-D)/q) := ⟨b, a.property.1, hquot.symm⟩
  refine ⟨⟨r, hb⟩, Subtype.ext ?_⟩
  rw [ha]
  funext i
  have he : (n-D)%q = z := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  change q * b i + fillDigit u r ((n-D)%q) i = q * b i + fillDigit u r z i
  rw [he]

/-- With a weight-one pivot, the nonpivot digits index all dilated representations.
Each fiber has target given by stripping the chosen digits and dividing by q. -/
private noncomputable def residueDilationEquiv {q : ℕ} {w : ι → ℕ} {A : Set ℕ} {u : ι} {n : ℕ}
    (hq : 0 < q) (hu : w u = 1) (hn : q * (∑ i, w i) ≤ n) :
    (Σ r : OffUnit u → Fin q, Rep w A ((n - residueWeight w u r) / q)) ≃
      Rep w (residueDilation q A) n :=
  Equiv.ofBijective (fromResidue hq hu hn)
    ⟨fromResidue_injective hq hu hn, fromResidue_surjective hq hu hn⟩

/-- Adjoining all lower digits after dilation multiplies the eventual ordered
count by the number of free residue digits. -/
theorem repCount_residueDilation {q : ℕ} {w : ι → ℕ} {A : Set ℕ} {u : ι} {N c : ℕ}
    (hq : 0 < q) (hu : w u = 1) (hw : ∀ i, 0 < w i)
    (hA : ∀ n ≥ N, repCount w A n = c) :
    ∀ n ≥ q * (N + ∑ i, w i), repCount w (residueDilation q A) n = q ^ (Fintype.card ι - 1) * c := by
  classical
  intro n hn
  have hbound : q * (∑ i, w i) ≤ n := by rw [mul_add] at hn; omega
  have hquot (r : OffUnit u → Fin q) : N ≤ (n - residueWeight w u r) / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have h := residueWeight_le w u r
    rw [mul_add] at hn
    rw [Nat.mul_comm N q]
    omega
  let _ (r : OffUnit u → Fin q) : Finite (Rep w A ((n - residueWeight w u r) / q)) :=
    finiteRep hw A _
  have hcard : Fintype.card (OffUnit u) = Fintype.card ι - 1 := by
    simpa only [OffUnit, Fintype.card_subtype_eq] using (Fintype.card_subtype_compl (p := fun i : ι => i = u))
  rw [repCount, ← Nat.card_congr (residueDilationEquiv (A := A) hq hu hbound), Nat.card_sigma]
  calc
    ∑ r : OffUnit u → Fin q, Nat.card (Rep w A ((n - residueWeight w u r) / q)) =
        ∑ _r : OffUnit u → Fin q, c := by
      apply Finset.sum_congr rfl
      intro r _
      exact hA _ (hquot r)
    _ = q ^ (Fintype.card ι - 1) * c := by simp [hcard, nsmul_eq_mul]

end Dilation

/-- The translate of a set by a nonnegative offset. -/
def translate (A : Set ℕ) (t : ℕ) : Set ℕ := (· + t) '' A

/-- Union of a finite family of translates of a common set. -/
def translateUnion {m : ℕ} (A : Set ℕ) (s : Fin m → ℕ) : Set ℕ :=
  ⋃ j, translate A (s j)

private def translateWeight {m : ℕ} (w : ι → ℕ) (s : Fin m → ℕ) (g : ι → Fin m) : ℕ :=
  score w (fun i => s (g i))

private theorem translateWeight_le {m : ℕ} (w : ι → ℕ) (s : Fin m → ℕ) (g : ι → Fin m) :
    translateWeight w s g ≤ (∑ i, w i) * (∑ j, s j) := by
  rw [translateWeight, score, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (g i)))

private def fromTranslate {m : ℕ} {w : ι → ℕ} {A : Set ℕ} {s : Fin m → ℕ} {n : ℕ}
    (hn : (∑ i, w i) * (∑ j, s j) ≤ n)
    (p : Σ g : ι → Fin m, Rep w A (n - translateWeight w s g)) :
    Rep w (translateUnion A s) n := by
  refine ⟨fun i => p.2.val i + s (p.1 i), ?_, ?_⟩
  · intro i
    exact Set.mem_iUnion.mpr ⟨p.1 i, p.2.val i, p.2.property.1 i, rfl⟩
  · change score w (fun i => p.2.val i + s (p.1 i)) = n
    rw [score_add]
    change score w p.2.val + translateWeight w s p.1 = n
    rw [show score w p.2.val = n - translateWeight w s p.1 from p.2.property.2,
      Nat.sub_add_cancel ((translateWeight_le _ _ _).trans hn)]

private theorem fromTranslate_injective {m : ℕ} {w : ι → ℕ} {A : Set ℕ}
    {s : Fin m → ℕ} {n : ℕ} (hn : (∑ i, w i) * (∑ j, s j) ≤ n)
    (hdis : Pairwise fun i j => Disjoint (translate A (s i)) (translate A (s j))) :
    Function.Injective (fromTranslate (A := A) hn) := by
  rintro ⟨g, x⟩ ⟨h, y⟩ he
  have hcoord (i : ι) : x.val i + s (g i) = y.val i + s (h i) :=
    congrArg (fun p : Rep w (translateUnion A s) n => p.val i) he
  have hg : g = h := by
    funext i
    by_contra ne
    exact Set.disjoint_left.mp (hdis ne) (show x.val i + s (g i) ∈ translate A (s (g i)) from
      ⟨x.val i, x.property.1 i, rfl⟩)
      (show x.val i + s (g i) ∈ translate A (s (h i)) from ⟨y.val i, y.property.1 i, (hcoord i).symm⟩)
  subst h
  congr 1
  exact Subtype.ext (funext fun i => Nat.add_right_cancel (hcoord i))

private theorem fromTranslate_surjective {m : ℕ} {w : ι → ℕ} {A : Set ℕ}
    {s : Fin m → ℕ} {n : ℕ} (hn : (∑ i, w i) * (∑ j, s j) ≤ n) :
    Function.Surjective (fromTranslate (A := A) hn) := by
  classical
  intro x
  have hc (i : ι) : ∃ g : Fin m, ∃ a ∈ A, a + s g = x.val i :=
    Set.mem_iUnion.mp (x.property.1 i)
  choose g a hA he using hc
  have hsum : score w a + translateWeight w s g = n := by
    have hx : score w x.val = n := x.property.2
    rw [show x.val = fun i => a i + s (g i) from (funext he).symm, score_add] at hx
    exact hx
  let ha : Rep w A (n - translateWeight w s g) := ⟨a, hA, by
    change score w a = n - translateWeight w s g
    omega⟩
  exact ⟨⟨g, ha⟩, Subtype.ext (funext he)⟩

/-- Disjointness makes the chosen translate unique in each ordered coordinate. -/
private noncomputable def translateUnionEquiv {m : ℕ} {w : ι → ℕ} {A : Set ℕ}
    {s : Fin m → ℕ} {n : ℕ} (hn : (∑ i, w i) * (∑ j, s j) ≤ n)
    (hdis : Pairwise fun i j => Disjoint (translate A (s i)) (translate A (s j))) :
    (Σ g : ι → Fin m, Rep w A (n - translateWeight w s g)) ≃ Rep w (translateUnion A s) n :=
  Equiv.ofBijective (fromTranslate hn) ⟨fromTranslate_injective hn hdis, fromTranslate_surjective hn⟩

/-- Taking m disjoint translates of a common set multiplies its eventual
ordered count by m to the power of the number of coordinates. -/
theorem repCount_translateUnion {m : ℕ} {w : ι → ℕ} {A : Set ℕ} {s : Fin m → ℕ} {N c : ℕ}
    (hdis : Pairwise fun i j => Disjoint (translate A (s i)) (translate A (s j)))
    (hw : ∀ i, 0 < w i) (hA : ∀ n ≥ N, repCount w A n = c) :
    ∀ n ≥ N + (∑ i, w i) * (∑ j, s j),
      repCount w (translateUnion A s) n = m ^ Fintype.card ι * c := by
  classical
  intro n hn
  have hbound : (∑ i, w i) * (∑ j, s j) ≤ n := by omega
  have htarget (g : ι → Fin m) : N ≤ n - translateWeight w s g := by
    have := translateWeight_le w s g
    omega
  let _ (g : ι → Fin m) : Finite (Rep w A (n - translateWeight w s g)) := finiteRep hw A _
  rw [repCount, ← Nat.card_congr (translateUnionEquiv hbound hdis), Nat.card_sigma]
  calc
    ∑ g : ι → Fin m, Nat.card (Rep w A (n - translateWeight w s g)) = ∑ _g : ι → Fin m, c := by
      apply Finset.sum_congr rfl
      intro g _
      exact hA _ (htarget g)
    _ = m ^ Fintype.card ι * c := by simp [nsmul_eq_mul]

#print axioms repCount_residueDilation
#print axioms repCount_translateUnion

end KiwiLean.P3a
