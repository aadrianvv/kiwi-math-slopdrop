import KiwiLean.R400.GoldbergMajorantEnvelopeGrid

/-!
# Monotone arithmetic in the literal original Goldberg cell

Widening can be propagated through both initialized rows, rounded powers,
harmonic factors, the final assembled vector and both exact readouts.
All expressions on the two sides are the old program's expressions.
-/
set_option autoImplicit false

namespace KiwiLean.R400.MajorantEnvelope

open Finset

def RowLE (a b : PackedMajorantRow) : Prop :=
  ∀ r : Fin 20, packedSlot a r ≤ packedSlot b r

theorem sum_map_le {α β : Type} [AddCommMonoid β] [Preorder β] [AddLeftMono β]
    (xs : List α) (f g : α → β) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem upwardDiv_mono {a b : ℕ} (h : a ≤ b) (d : ℕ) : upwardDiv a d ≤ upwardDiv b d := by
  have quot : a / d ≤ b / d := Nat.div_le_div_right h
  unfold upwardDiv
  by_cases eq : a / d = b / d
  · by_cases remB : b % d = 0
    · have splitA := Nat.mod_add_div a d
      have splitB := Nat.mod_add_div b d
      rw [eq] at splitA
      have remA : a % d = 0 := by omega
      simp [eq, remA, remB]
    · simp only [remB, ↓reduceIte]
      split <;> omega
  · have strict := lt_of_le_of_ne quot eq
    split <;> split <;> omega

theorem packedRoundedCyclicDiv_le {a b a' b' : PackedMajorantRow}
    (ha : RowLE a a') (hb : RowLE b b') (d : ℕ) :
    RowLE (packedRoundedCyclicDiv d a b) (packedRoundedCyclicDiv d a' b') := by
  intro r
  have left := packedRoundedCyclicDiv_slot d a b r
  have right := packedRoundedCyclicDiv_slot d a' b' r
  change packedSlot (packedRoundedCyclicDiv d a b) r =
    upwardDiv (∑ j : Fin 20, packedSlot a j * packedSlot b (r - j)) _ at left
  change packedSlot (packedRoundedCyclicDiv d a' b') r =
    upwardDiv (∑ j : Fin 20, packedSlot a' j * packedSlot b' (r - j)) _ at right
  rw [left, right]
  exact upwardDiv_mono (Finset.sum_le_sum fun j _ => Nat.mul_le_mul (ha j) (hb (r - j))) _

theorem packedPower_le {base wider : PackedMajorantRow} (h : RowLE base wider)
    (divisor : ℕ → ℕ) (k : ℕ) :
    RowLE (packedPower base divisor k) (packedPower wider divisor k) := by
  induction k with
  | zero => intro r; exact le_rfl
  | succ k ih => exact packedRoundedCyclicDiv_le ih h (divisor (k + 1))

private theorem cacheLast (row : PackedMajorantRow) (divisor : ℕ → ℕ) (k : ℕ) :
    (packedPowersUpTo row divisor k).getLastD packedIdentity = packedPower row divisor k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [packedPowersUpTo]
    have last (xs : List PackedMajorantRow) (x : PackedMajorantRow) :
        (xs ++ [x]).getLastD packedIdentity = x := by simp
    rw [last, ih]
    rfl

private theorem cacheEq (row : PackedMajorantRow) (divisor : ℕ → ℕ) (k : ℕ) :
    packedPowersUpTo row divisor k = (List.range (k + 1)).map (packedPower row divisor) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [packedPowersUpTo, cacheLast, ih, List.range_succ (n := n + 1), List.map_append]
    rfl

private theorem cacheAt (row : PackedMajorantRow) (divisor : ℕ → ℕ) (j : ℕ) (hj : j < 33) :
    (packedPowersUpTo row divisor 32).getD j packedIdentity = packedPower row divisor j := by
  rw [cacheEq]
  have inRange : j < ((List.range 33).map (packedPower row divisor)).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ inRange]
  simp

private theorem cacheAt_le {a b : PackedMajorantRow} (h : RowLE a b) (divisor : ℕ → ℕ)
    {j : ℕ} (hj : j < 33) :
    RowLE ((packedPowersUpTo a divisor 32).getD j packedIdentity)
      ((packedPowersUpTo b divisor 32).getD j packedIdentity) := by
  rw [cacheAt a divisor j hj, cacheAt b divisor j hj]
  exact packedPower_le h divisor j

theorem initialCoefficientCap_le_of_widen {L lo hi H : ℤ} (low : L ≤ lo) (high : hi ≤ H)
    (n : ℕ) (negative : Bool) :
    initialCoefficientCap lo hi n negative ≤ initialCoefficientCap L H n negative := by
  have ha : (if negative then 323 + hi else 323 - lo : ℤ) ≤
      (if negative then 323 + H else 323 - L : ℤ) := by
    cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hb : (if negative then 323 - lo else 323 + hi : ℤ) ≤
      (if negative then 323 - L else 323 + H : ℤ) := by
    cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have pos : (0 : ℚ) ≤ majorantRatio := by norm_num [majorantRatio]
  have den : 0 ≤ 1000 * (1 - majorantRatio ^ (4 * n)) := by
    apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (pow_le_one₀ pos (by norm_num [majorantRatio]))
  unfold initialCoefficientCap
  apply div_le_div_of_nonneg_right _ den
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg pos _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (by exact_mod_cast ha) (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (pow_nonneg pos _))

theorem initialRows_mono {a b : ℕ → Bool → ℚ} (h : ∀ n neg, a n neg ≤ b n neg) :
    RowLE (initialMajorantRow a) (initialMajorantRow b) := by
  intro r
  have term (n : ℕ) (neg : Bool) : initialSlotCharge a n neg r ≤ initialSlotCharge b n neg r := by
    unfold initialSlotCharge
    split
    · exact scaledCeil_mono (h n neg)
    · exact le_rfl
  simp only [packedSlot, initialMajorantRow, Vector.getElem_ofFn]
  apply Nat.add_le_add_left
  exact sum_map_le _ _ _ fun i _ => Nat.add_le_add (term (i + 1) false) (term (i + 1) true)

theorem initialMajorantRows_le_of_widen (t : ℕ) {L lo hi H : ℤ} (low : L ≤ lo) (high : hi ≤ H) :
    RowLE (initialMajorantRows t lo hi).1 (initialMajorantRows t L H).1 ∧
    RowLE (initialMajorantRows t lo hi).2.1 (initialMajorantRows t L H).2.1 ∧
    RowLE (initialMajorantRows t lo hi).2.2 (initialMajorantRows t L H).2.2 := by
  refine ⟨initialRows_mono (initialCoefficientCap_le_of_widen low high), ?_, ?_⟩
  · apply initialRows_mono
    intro n neg
    exact mul_le_mul_of_nonneg_left (initialCoefficientCap_le_of_widen low high n neg)
      (Nat.cast_nonneg _)
  · apply initialRows_mono
    intro n neg
    exact mul_le_mul_of_nonneg_left (initialCoefficientCap_le_of_widen low high n neg)
      (Nat.cast_nonneg _)

theorem rowMass_le_of_rowLE {a b : PackedMajorantRow} (h : RowLE a b) : rowMass a ≤ rowMass b :=
  sum_map_le _ _ _ fun i _ => h i

private theorem log_le {Q Q' : PackedMajorantRow} (hQ : RowLE Q Q') (r : Fin 20) :
    logPowerSum (packedPowersUpTo Q (fun _ => 1) 32) r ≤
      logPowerSum (packedPowersUpTo Q' (fun _ => 1) 32) r := by
  unfold logPowerSum
  apply sum_map_le
  intro i hi
  have index : i < 31 := List.mem_range.mp hi
  exact upwardDiv_mono (cacheAt_le hQ (fun _ => 1) (by omega : i + 2 < 33) r) _

private theorem expPowerSum_le {P P' : PackedMajorantRow} (hP : RowLE P P') (n : ℕ) (r : Fin 20) :
    expPowerSum (packedPowersUpTo P id 32) n r ≤ expPowerSum (packedPowersUpTo P' id 32) n r := by
  unfold expPowerSum
  apply sum_map_le
  intro i hi
  exact Nat.mul_le_mul_right _ (cacheAt_le hP id (List.mem_range.mp hi) r)

private theorem harmonicRow_le {P P' : PackedMajorantRow} (hP : RowLE P P')
    (t n : ℕ) (lo hi L H : ℤ) (negative : Bool)
    (factor : scaledCeil (expUpperRational (expArgument lo hi n negative)) ≤
      scaledCeil (expUpperRational (expArgument L H n negative))) :
    RowLE (numericHarmonicRow (packedPowersUpTo P id 32) t lo hi n negative)
      (numericHarmonicRow (packedPowersUpTo P' id 32) t L H n negative) := by
  intro r
  simp only [packedSlot, numericHarmonicRow, Vector.getElem_ofFn, scaledHarmonicCharge]
  apply upwardDiv_mono
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ factor)
    (Nat.add_le_add_right (expPowerSum_le hP n (shiftedSlotIndex r (harmonicIndex n negative))) _)

set_option maxHeartbeats 1000000 in
theorem assembleMajorantRow_le (t : ℕ) {lo hi L H : ℤ}
    {P Q D P' Q' D' : PackedMajorantRow}
    (hP : RowLE P P') (hQ : RowLE Q Q') (hD : RowLE D D')
    (factors : ∀ n ≤ 10, ∀ negative,
      scaledCeil (expUpperRational (expArgument lo hi n negative)) ≤
        scaledCeil (expUpperRational (expArgument L H n negative))) :
    RowLE (assembleMajorantRow t lo hi P Q D) (assembleMajorantRow t L H P' Q' D') := by
  intro r
  simp only [packedSlot, assembleMajorantRow, Vector.getElem_ofFn, List.map_map]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.add_le_add (hD r) (log_le hQ r))
  apply sum_map_le
  intro i member
  have hn : i + 1 ≤ 10 := List.mem_range.mp member
  exact Nat.add_le_add
    (harmonicRow_le hP t (i + 1) lo hi L H false (factors _ hn false) r)
    (harmonicRow_le hP t (i + 1) lo hi L H true (factors _ hn true) r)

theorem majorantReadout_mono {a b : PackedMajorantRow} (h : RowLE a b) :
    (majorantReadout a).1 ≤ (majorantReadout b).1 ∧
      (majorantReadout a).2 ≤ (majorantReadout b).2 := by
  have rNonneg : (0 : ℚ) ≤ majorantRatio := by norm_num [majorantRatio]
  have scaleNonneg : (0 : ℚ) ≤ majorantScale := by positivity
  constructor
  · change majorantRatio * (packedSlot a 1 : ℚ) / (majorantScale : ℚ) ≤
      majorantRatio * (packedSlot b 1 : ℚ) / (majorantScale : ℚ)
    apply div_le_div_of_nonneg_right _ scaleNonneg
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h (1 : Fin 20)) rNonneg
  · simp only [majorantReadout]
    apply div_le_div_of_nonneg_right _ (mul_nonneg scaleNonneg (sub_nonneg.mpr
      (pow_le_one₀ rNonneg (by norm_num [majorantRatio]))))
    apply sum_map_le
    intro j _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h (Fin.ofNat 20 (j + 2))) (pow_nonneg rNonneg _)

theorem assembledReadout_le_of_widen (t : ℕ) {L lo hi H : ℤ}
    (lowEnd : -323 ≤ L) (low : L ≤ lo) (ordered : lo ≤ hi) (high : hi ≤ H) (highEnd : H ≤ 323) :
    let inner := initialMajorantRows t lo hi
    let outer := initialMajorantRows t L H
    let a := majorantReadout (assembleMajorantRow t lo hi inner.1 inner.2.1 inner.2.2)
    let b := majorantReadout (assembleMajorantRow t L H outer.1 outer.2.1 outer.2.2)
    a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  obtain ⟨hp,hq,hd⟩ := initialMajorantRows_le_of_widen t low high
  exact majorantReadout_mono (assembleMajorantRow_le t hp hq hd
    (fun _ hn neg => exponentialFactor_le_of_widen lowEnd low ordered high highEnd hn neg))

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.assembledReadout_le_of_widen
