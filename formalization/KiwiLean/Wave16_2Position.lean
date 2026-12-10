module

public import KiwiLean.Wave16_2Core
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.Group.Conj

/-! Invariant blocks of the full boundary cycle and the positional divisor test. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv.Perm MulAction
open scoped Pointwise

variable {n : ℕ} [NeZero n] {D : Equiv.Perm (Fin n)}

omit [NeZero n] in
theorem cycle_univ_finset (hcycle : D.IsCycleOn Set.univ) :
    D.IsCycleOn (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
  simpa using hcycle

/-- Number the positions by the full cycle, beginning at position zero. -/
noncomputable def cyclePositions (hcycle : D.IsCycleOn Set.univ) : Fin n ≃ Fin n := by
  classical
  let Z : Fin n := 0
  let C := cycle_univ_finset hcycle
  have hZ : Z ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ Z
  refine Equiv.ofBijective (fun i : Fin n => (D^i.val) Z) ⟨?_, ?_⟩
  · intro i j h
    have hc := (C.pow_apply_eq_pow_apply hZ).mp h
    have hc' : i.val ≡ j.val [MOD n] := by simpa using hc
    exact Fin.ext (hc'.eq_of_lt_of_lt i.isLt j.isLt)
  · intro x
    obtain ⟨i, hi, he⟩ := C.exists_pow_eq hZ (Finset.mem_univ x)
    exact ⟨⟨i, by simpa using hi⟩,he⟩

@[simp] theorem cyclePositions_apply (hcycle : D.IsCycleOn Set.univ) (i : Fin n) :
    cyclePositions hcycle i = (D^i.val) 0 := rfl

@[simp] theorem cyclePositions_zero (hcycle : D.IsCycleOn Set.univ) :
    cyclePositions hcycle 0 = 0 := by simp

/-- Two positions have the same cycle label modulo the selected divisor. -/
def congruentPositions (hcycle : D.IsCycleOn Set.univ) (c : ℕ) (x y : Fin n) : Prop :=
  ((cyclePositions hcycle).symm x).val ≡ ((cyclePositions hcycle).symm y).val [MOD c]

@[simp] theorem congruentPositions_positions (hcycle : D.IsCycleOn Set.univ) (c : ℕ)
    (i j : Fin n) :
    congruentPositions hcycle c (cyclePositions hcycle i) (cyclePositions hcycle j) ↔
      i.val ≡ j.val [MOD c] := by
  simp only [congruentPositions, Equiv.symm_apply_apply]

private def zposition (D : Equiv.Perm (Fin n)) (k : ℤ) : Fin n := (D^k) 0

private theorem zposition_surjective (hcycle : D.IsCycleOn Set.univ) :
    Function.Surjective (zposition D) :=
  fun x => hcycle.2 (Set.mem_univ (0:Fin n)) (Set.mem_univ x)

private theorem zposition_apply_cyclePosition (hcycle : D.IsCycleOn Set.univ) (i : Fin n) :
    zposition D (i.val : ℤ) = cyclePositions hcycle i := by
  simp [zposition]

private theorem zposition_modEq (hcycle : D.IsCycleOn Set.univ) (i j : ℤ) :
    zposition D i = zposition D j ↔ i ≡ j [ZMOD (n:ℤ)] := by
  simpa [zposition] using (cycle_univ_finset hcycle).zpow_apply_eq_zpow_apply
    (Finset.mem_univ (0:Fin n)) (m := i) (n := j)

private theorem cycleLabel_modEq (hcycle : D.IsCycleOn Set.univ) (i : ℤ) :
    ((((cyclePositions hcycle).symm (zposition D i)).val : ℕ) : ℤ) ≡ i [ZMOD (n:ℤ)] := by
  apply (zposition_modEq hcycle _ _).mp
  rw [zposition_apply_cyclePosition hcycle, Equiv.apply_symm_apply]

private theorem congruentPositions_zposition (hcycle : D.IsCycleOn Set.univ) {c : ℕ} (hc : c ∣ n)
    (i j : ℤ) :
    congruentPositions hcycle c (zposition D i) (zposition D j) ↔ i ≡ j [ZMOD (c:ℤ)] := by
  have hdiv : (c:ℤ) ∣ n := by exact_mod_cast hc
  have hi := (cycleLabel_modEq hcycle i).of_dvd hdiv
  have hj := (cycleLabel_modEq hcycle j).of_dvd hdiv
  rw [congruentPositions, ← Int.natCast_modEq_iff]
  exact ⟨fun h => hi.symm.trans (h.trans hj), fun h => hi.trans (h.trans hj.symm)⟩

private theorem reflection_zposition (R : Equiv.Perm (Fin n))
    (href : R*D*R⁻¹ = D⁻¹) {t : ℤ} (ht : zposition D t = R 0) (i : ℤ) :
    R (zposition D i) = zposition D (t-i) := by
  have hp : R*D^i*R⁻¹ = D^(-i) := by rw [← conj_zpow, href, inv_zpow']
  have h : R*D^i = D^(-i)*R := by rw [← hp, mul_assoc, inv_mul_cancel, mul_one]
  have he := congrArg (fun p : Equiv.Perm (Fin n) => p 0) h
  change R ((D^i) 0) = (D^(-i)) (R 0) at he
  rw [← ht] at he
  simpa only [zposition, sub_eq_add_neg, add_comm t (-i), zpow_add, coe_mul, Function.comp_apply]
    using he

private theorem congruentPositions_reflection (hcycle : D.IsCycleOn Set.univ)
    (R : Equiv.Perm (Fin n)) (href : R*D*R⁻¹ = D⁻¹) {c : ℕ} (hc : c ∣ n) :
    ∀ x y, congruentPositions hcycle c x y → congruentPositions hcycle c (R x) (R y) := by
  obtain ⟨t, ht⟩ := zposition_surjective hcycle (R 0)
  intro x y h
  obtain ⟨i, rfl⟩ := zposition_surjective hcycle x
  obtain ⟨j, rfl⟩ := zposition_surjective hcycle y
  rw [reflection_zposition R href ht i, reflection_zposition R href ht j,
    congruentPositions_zposition hcycle hc]
  exact (Int.ModEq.refl t).sub ((congruentPositions_zposition hcycle hc i j).mp h)

private def preserving {α : Type*} (R : α → α → Prop) : Subgroup (Equiv.Perm α) where
  carrier := {p | ∀ x y, R (p x) (p y) ↔ R x y}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

omit [NeZero n] in
private theorem rev_preserving {s : ℕ} {R : Fin n → Fin n → Prop}
    (h : ∀ x y, R x y → R (rev n s x) (rev n s y)) :
    rev n s ∈ preserving R := by
  intro x y
  refine ⟨?_, h x y⟩
  intro hh
  have h₂ := h _ _ hh
  have hi (u : Fin n) : rev n s (rev n s u) = u := (rev n s).left_inv u
  simpa only [hi] using h₂

variable {m k : ℕ}

/-- The published test checks just the cycle labels of two positions and their
images under either proper prefix reversal. -/
def positionTest (hcycle : (comm n m k).IsCycleOn Set.univ) : Prop :=
  ∀ c : ℕ, c ∣ n → 1 < c → c < n → ∃ i j : Fin n,
    i.val ≡ j.val [MOD c] ∧
      (¬ congruentPositions hcycle c
        (rev n k (cyclePositions hcycle i)) (rev n k (cyclePositions hcycle j)) ∨
       ¬ congruentPositions hcycle c
        (rev n m (cyclePositions hcycle i)) (rev n m (cyclePositions hcycle j)))

private theorem positionTest_iff (hcycle : (comm n m k).IsCycleOn Set.univ) :
    positionTest hcycle ↔ ∀ c : ℕ, c ∣ n → 1 < c → c < n →
      ¬ ∀ x y, congruentPositions hcycle c x y →
        congruentPositions hcycle c (rev n k x) (rev n k y) ∧
          congruentPositions hcycle c (rev n m x) (rev n m y) := by
  classical
  constructor
  · intro h c hd h1 hn hkeep
    obtain ⟨i,j,hij,hbreak⟩ := h c hd h1 hn
    have H := hkeep (cyclePositions hcycle i) (cyclePositions hcycle j)
      ((congruentPositions_positions hcycle c i j).mpr hij)
    exact hbreak.elim (fun h => h H.1) (fun h => h H.2)
  · intro h c hd h1 hn
    have H := h c hd h1 hn
    push Not at H
    obtain ⟨x,y,hxy,hbreak⟩ := H
    obtain ⟨i,rfl⟩ := (cyclePositions hcycle).surjective x
    obtain ⟨j,rfl⟩ := (cyclePositions hcycle).surjective y
    exact ⟨i,j,(congruentPositions_positions hcycle c i j).mp hxy,by tauto⟩

omit [NeZero n] in
private theorem commGroup_pretransitive (hcycle : (comm n m k).IsCycleOn Set.univ) :
    IsPretransitive (group n m k) (Fin n) where
  exists_smul_eq x y := by
    obtain ⟨a, ha⟩ := hcycle.2 (Set.mem_univ x) (Set.mem_univ y)
    exact ⟨⟨_, (group n m k).zpow_mem (comm_mem n m k) a⟩, ha⟩

private def commPower (n m k : ℕ) (i : ℤ) : group n m k :=
  ⟨(comm n m k)^i, (group n m k).zpow_mem (comm_mem n m k) i⟩

private theorem commPower_smul_zposition (i j : ℤ) :
    commPower n m k i • zposition (comm n m k) j = zposition (comm n m k) (i+j) := by
  change ((comm n m k)^i) (((comm n m k)^j) 0) = ((comm n m k)^(i+j)) 0
  rw [zpow_add]
  rfl

private theorem commPower_smul_zero (i : ℤ) :
    commPower n m k i • (0:Fin n) = zposition (comm n m k) i := rfl

private theorem block_of_preserving {R : Fin n → Fin n → Prop} (hR : Equivalence R)
    (hkeep : group n m k ≤ preserving R) :
    IsBlock (group n m k) {x | R x 0} := by
  apply isBlock_iff_smul_eq_of_mem.mpr
  intro g a ha hga
  have hg : ∀ x y, R (g • x) (g • y) ↔ R x y := hkeep g.prop
  change R a 0 at ha
  change R (g • a) 0 at hga
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Set.mem_smul_set.mp hx
    change R b 0 at hb
    exact hR.trans ((hg b a).mpr (hR.trans hb (hR.symm ha))) hga
  · intro x hx
    change R x 0 at hx
    have h : R (g⁻¹ • x) a := (hg (g⁻¹ • x) a).mp
      (by simpa only [smul_inv_smul] using hR.trans hx (hR.symm hga))
    exact Set.mem_smul_set.mpr ⟨g⁻¹ • x, hR.trans h ha, smul_inv_smul g x⟩

/-- A block containing position zero pulls back to an additive subgroup of
the integers under the map of cyclic powers. -/
private def blockExponents {B : Set (Fin n)} (hB : IsBlock (group n m k) B)
    (hzero : (0:Fin n) ∈ B) : AddSubgroup ℤ where
  carrier := {i | zposition (comm n m k) i ∈ B}
  zero_mem' := by simpa [zposition] using hzero
  add_mem' := by
    intro i j hi hj
    change zposition (comm n m k) i ∈ B at hi
    change zposition (comm n m k) j ∈ B at hj
    change zposition (comm n m k) (i+j) ∈ B
    have he : commPower n m k i • B = B := hB.smul_eq_of_mem hzero hi
    have h := Set.smul_mem_smul_set (a := commPower n m k i) hj
    rwa [he, commPower_smul_zposition] at h
  neg_mem' := by
    intro i hi
    change zposition (comm n m k) i ∈ B at hi
    change zposition (comm n m k) (-i) ∈ B
    let g := commPower n m k i
    have he : g • B = B := hB.smul_eq_of_mem hzero hi
    have hinv : g⁻¹ • B = B := calc
      _ = g⁻¹ • (g • B) := congrArg (g⁻¹ • ·) he.symm
      _ = _ := inv_smul_smul g B
    have h := Set.smul_mem_smul_set (a := g⁻¹) hzero
    rw [hinv] at h
    change ((comm n m k)^i)⁻¹ 0 ∈ B at h
    simpa only [zposition, zpow_neg] using h

private theorem blockExponents_dvd (hcycle : (comm n m k).IsCycleOn Set.univ)
    {B : Set (Fin n)} (hB : IsBlock (group n m k) B) (hzero : (0:Fin n) ∈ B) :
    ∃ c : ℕ, c ∣ n ∧ ∀ i : ℤ, zposition (comm n m k) i ∈ B ↔ (c:ℤ) ∣ i := by
  let S := blockExponents hB hzero
  obtain ⟨a,ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top S).mp inferInstance
  have hmem (i : ℤ) : zposition (comm n m k) i ∈ B ↔ (a.natAbs:ℤ) ∣ i := by
    change i ∈ S ↔ _
    rw [← ha, AddSubgroup.mem_zmultiples_iff, Int.natAbs_dvd]
    exact ⟨fun ⟨b,h⟩ => ⟨b, by simpa [zsmul_eq_mul, mul_comm] using h.symm⟩,
      fun ⟨b,h⟩ => ⟨b, by simpa [zsmul_eq_mul, mul_comm] using h.symm⟩⟩
  have hperiod : zposition (comm n m k) (n:ℤ) = 0 := by
    simpa [zposition] using
      (cycle_univ_finset hcycle).pow_card_apply (Finset.mem_univ (0:Fin n))
  exact ⟨a.natAbs, by exact_mod_cast (hmem n).mp (hperiod.symm ▸ hzero), hmem⟩

private theorem zposition_mem_translate_iff {B : Set (Fin n)} {c : ℕ}
    (hmem : ∀ i : ℤ, zposition (comm n m k) i ∈ B ↔ (c:ℤ) ∣ i) (i j : ℤ) :
    zposition (comm n m k) j ∈ commPower n m k i • B ↔ (c:ℤ) ∣ j-i := by
  have he : commPower n m k i • zposition (comm n m k) (j-i) = zposition (comm n m k) j := by
    rw [commPower_smul_zposition, show i+(j-i)=j by omega]
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := Set.mem_smul_set.mp h
    have hyeq : y = zposition (comm n m k) (j-i) :=
      (MulAction.injective (commPower n m k i)) (hy'.trans he.symm)
    exact (hmem (j-i)).mp (hyeq ▸ hy)
  · intro h
    exact Set.mem_smul_set.mpr ⟨_, (hmem (j-i)).mpr h, he⟩

private theorem block_preserves_congruence (hcycle : (comm n m k).IsCycleOn Set.univ)
    {B : Set (Fin n)} (hB : IsBlock (group n m k) B) (hzero : (0:Fin n) ∈ B)
    {c : ℕ} (hc : c ∣ n) (hmem : ∀ i : ℤ, zposition (comm n m k) i ∈ B ↔ (c:ℤ) ∣ i)
    (g : group n m k) (x y : Fin n) (hxy : congruentPositions hcycle c x y) :
    congruentPositions hcycle c (g • x) (g • y) := by
  obtain ⟨i,rfl⟩ := zposition_surjective hcycle x
  obtain ⟨j,rfl⟩ := zposition_surjective hcycle y
  obtain ⟨a,ha⟩ := zposition_surjective hcycle (g • zposition (comm n m k) i)
  obtain ⟨b,hb⟩ := zposition_surjective hcycle (g • zposition (comm n m k) j)
  have hi : zposition (comm n m k) i ∈ commPower n m k i • B :=
    Set.mem_smul_set.mpr ⟨0,hzero,commPower_smul_zero i⟩
  have hj : zposition (comm n m k) j ∈ commPower n m k i • B :=
    (zposition_mem_translate_iff hmem i j).mpr
      (Int.modEq_iff_dvd.mp ((congruentPositions_zposition hcycle hc i j).mp hxy))
  have hA : zposition (comm n m k) a ∈ commPower n m k a • B :=
    Set.mem_smul_set.mpr ⟨0,hzero,commPower_smul_zero a⟩
  have hAg : zposition (comm n m k) a ∈ (g*commPower n m k i) • B := by
    rw [ha, mul_smul]
    exact Set.smul_mem_smul_set hi
  have he : (g*commPower n m k i) • B = commPower n m k a • B :=
    hB.smul_eq_smul_of_nonempty ⟨_,hAg,hA⟩
  have hB' : zposition (comm n m k) b ∈ commPower n m k a • B := by
    rw [← he, hb, mul_smul]
    exact Set.smul_mem_smul_set hj
  rw [← ha, ← hb, congruentPositions_zposition hcycle hc]
  exact Int.modEq_iff_dvd.mpr ((zposition_mem_translate_iff hmem a b).mp hB')

/-- With the full boundary cycle and its reflection, the published
residue test is equivalent to primitivity of the actual reversal group. -/
theorem positionTest_iff_preprimitive (hcycle : (comm n m k).IsCycleOn Set.univ)
    (href : rev n n*comm n m k*(rev n n)⁻¹ = (comm n m k)⁻¹) :
    positionTest hcycle ↔ IsPreprimitive (group n m k) (Fin n) := by
  rw [positionTest_iff hcycle]
  constructor
  · intro htest
    have _ : IsPretransitive (group n m k) (Fin n) := commGroup_pretransitive hcycle
    apply IsPreprimitive.of_isTrivialBlock_base (0:Fin n)
    intro B hzero hB
    obtain ⟨c,hc,hmem⟩ := blockExponents_dvd hcycle hB hzero
    have hn : 0 < n := NeZero.pos n
    have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc hn
    have hcle := Nat.le_of_dvd hn hc
    by_cases h1 : c = 1
    · right
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i,rfl⟩ := zposition_surjective hcycle x
      exact (hmem i).mpr (by simp [h1])
    by_cases hcn : c = n
    · left
      intro x hx y hy
      obtain ⟨i,rfl⟩ := zposition_surjective hcycle x
      obtain ⟨j,rfl⟩ := zposition_surjective hcycle y
      apply (zposition_modEq hcycle i j).mpr
      apply Int.modEq_iff_dvd.mpr
      rw [← hcn]
      exact dvd_sub ((hmem j).mp hy) ((hmem i).mp hx)
    exfalso
    apply htest c hc (by omega) (by omega)
    intro x y hxy
    exact ⟨block_preserves_congruence hcycle hB hzero hc hmem ⟨_,revK_mem n m k⟩ x y hxy,
      block_preserves_congruence hcycle hB hzero hc hmem ⟨_,revM_mem n m k⟩ x y hxy⟩
  · intro hprim c hc h1 hn hkeep
    let R := congruentPositions hcycle c
    have hR : Equivalence R := ⟨fun _ => Nat.ModEq.refl _,
      fun h => h.symm, fun h h' => h.trans h'⟩
    have hg : group n m k ≤ preserving R := by
      unfold group
      apply (Subgroup.closure_le _).mpr
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact rev_preserving (congruentPositions_reflection hcycle _ href hc)
      · exact rev_preserving fun x y h => (hkeep x y h).2
      · exact rev_preserving fun x y h => (hkeep x y h).1
    have hB := block_of_preserving hR hg
    have hzero : (0 : Fin n) ∈ {x | R x 0} := hR.refl _
    have hn' : 1 < n := by omega
    let ic : Fin n := ⟨c,hn⟩
    let i1 : Fin n := ⟨1,hn'⟩
    have hcMem : cyclePositions hcycle ic ∈ {x | R x 0} := by
      change congruentPositions hcycle c (cyclePositions hcycle ic) 0
      rw [← cyclePositions_zero hcycle, congruentPositions_positions]
      simp [ic, Nat.ModEq]
    have hne : cyclePositions hcycle ic ≠ 0 := by
      intro he
      have hi := (cyclePositions hcycle).injective (he.trans (cyclePositions_zero hcycle).symm)
      have hv := congrArg Fin.val hi
      change c = 0 at hv
      omega
    have h1notMem : cyclePositions hcycle i1 ∉ {x | R x 0} := by
      change ¬congruentPositions hcycle c (cyclePositions hcycle i1) 0
      rw [← cyclePositions_zero hcycle, congruentPositions_positions]
      simp [i1, Nat.ModEq, Nat.mod_eq_of_lt h1]
    rcases hprim.isTrivialBlock_of_isBlock hB with hsingle | hall
    · exact hne (hsingle hcMem hzero)
    · exact h1notMem (hall.symm ▸ Set.mem_univ _)

end KiwiLean.Wave16_2

#print axioms KiwiLean.Wave16_2.positionTest_iff_preprimitive
