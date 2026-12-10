module
public import KiwiLean.Wave56_7EulerRoots
public import KiwiLean.Wave56_7Interlace
public import KiwiLean.Wave56_7Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Eulerian inputs to the paired residue formulas. -/
@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial Finset Set

/-- Consecutive-gap consequence of Corollary 3.4 of arXiv:2611.37621v1
on the ordinary root interval (-1,0). Degrees are zero-indexed. -/
def EulerianTwoStepPrior : Prop :=
  ∀ (j : ℕ) {a b : ℝ}, a ∈ Ioo (-1 : ℝ) 0 → b ∈ Ioo (-1 : ℝ) 0 → a < b →
    (eulerOrd (j+2)).eval a = 0 → (eulerOrd (j+2)).eval b = 0 →
    (∀ x ∈ Ioo a b, (eulerOrd (j+2)).eval x ≠ 0) →
    ∃ x ∈ Ioo a b, (eulerOrd j).eval x = 0

noncomputable def eulerRootsFinset (k : ℕ) : Finset ℝ :=
  Finset.univ.image (eulerRoot k)

noncomputable def eulerPositiveRoots (k : ℕ) : Finset ℝ :=
  (eulerRootsFinset k).filter (fun x => 0 < x)

def eulerHasZero (k : ℕ) : Bool := decide (k%2=1)

theorem mem_eulerRootsFinset {k : ℕ} {x : ℝ} :
    x ∈ eulerRootsFinset k ↔ (eulerC k).eval x = 0 := by
  have h : x ∈ eulerRootsFinset k ↔ x ∈ (eulerC k).roots := by
    rw [(isEulerRootEnum_eulerRoot k).roots_eq]
    rfl
  exact h.trans (mem_roots (eulerC_ne_zero k))

theorem mem_eulerPositiveRoots {k : ℕ} {x : ℝ} :
    x ∈ eulerPositiveRoots k ↔ 0 < x ∧ (eulerC k).eval x = 0 := by
  simp only [eulerPositiveRoots, mem_filter, mem_eulerRootsFinset, and_comm]

private theorem eulerRootsFinset_neg {k : ℕ} {x : ℝ} (hx : x ∈ eulerRootsFinset k) :
    -x ∈ eulerRootsFinset k := by
  rw [mem_eulerRootsFinset, eulerC_eval_neg, mem_eulerRootsFinset.mp hx, mul_zero]

theorem eulerRootsFinset_card (k : ℕ) : (eulerRootsFinset k).card = k := by
  rw [eulerRootsFinset, card_image_of_injective _ (isEulerRootEnum_eulerRoot k).strictMono.injective,
    card_univ, Fintype.card_fin]

theorem eulerRootsFinset_mem_Ioo {k : ℕ} {x : ℝ} (hx : x ∈ eulerRootsFinset k) :
    x ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (isEulerRootEnum_eulerRoot k).interior i

private theorem eulerRoots_eq_mirrored_aux (k : ℕ) :
    mirroredRoots (eulerPositiveRoots k) (decide ((0:ℝ) ∈ eulerRootsFinset k)) = eulerRootsFinset k := by
  classical
  ext x
  have hz : x ∈ (if decide ((0:ℝ) ∈ eulerRootsFinset k) then ({0} : Finset ℝ) else ∅)
      ↔ (0:ℝ) ∈ eulerRootsFinset k ∧ x = 0 := by
    by_cases h : (0:ℝ) ∈ eulerRootsFinset k <;> simp [h]
  simp only [mirroredRoots, Finset.mem_union, hz]
  constructor
  · intro h
    rcases h with (hx | hx) | ⟨h,rfl⟩
    · exact (mem_filter.mp hx).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact eulerRootsFinset_neg (mem_filter.mp hy).1
    · exact h
  · intro hx
    rcases lt_trichotomy x 0 with h|rfl|h
    · exact Or.inl (Or.inr (Finset.mem_image.mpr
        ⟨-x, mem_filter.mpr ⟨eulerRootsFinset_neg hx, neg_pos.mpr h⟩, neg_neg _⟩))
    · exact Or.inr ⟨hx,rfl⟩
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx,h⟩))

private theorem euler_has_zero_eq_decide_root (k : ℕ) :
    eulerHasZero k = decide ((0:ℝ) ∈ eulerRootsFinset k) := by
  classical
  have hpos : ∀ x ∈ eulerPositiveRoots k, 0 < x := fun _ h => (mem_filter.mp h).2
  have hcard := mirroredRoots_card (eulerPositiveRoots k) hpos (decide ((0:ℝ) ∈ eulerRootsFinset k))
  rw [eulerRoots_eq_mirrored_aux,eulerRootsFinset_card] at hcard
  by_cases h : (0:ℝ) ∈ eulerRootsFinset k
  · simp only [h,decide_true,ite_true] at hcard
    simp [eulerHasZero,h,show k%2=1 by omega]
  · simp only [h,decide_false,Bool.false_eq_true,ite_false] at hcard
    simp [eulerHasZero,h,show k%2=0 by omega]

theorem eulerRoots_eq_mirrored (k : ℕ) :
    mirroredRoots (eulerPositiveRoots k) (eulerHasZero k) = eulerRootsFinset k := by
  rw [euler_has_zero_eq_decide_root,eulerRoots_eq_mirrored_aux]

theorem eulerPositiveRoots_card (k : ℕ) : (eulerPositiveRoots k).card = k/2 := by
  have hpos : ∀ x ∈ eulerPositiveRoots k, 0 < x := fun _ h => (mem_filter.mp h).2
  have hcard := mirroredRoots_card (eulerPositiveRoots k) hpos (eulerHasZero k)
  rw [eulerRoots_eq_mirrored,eulerRootsFinset_card] at hcard
  by_cases hodd : k%2=1 <;> simp [eulerHasZero,hodd] at hcard <;> omega

theorem eulerC_eq_mirrored_nodal (k : ℕ) :
    eulerC k = C ((k+1).factorial : ℝ) *
      Lagrange.nodal (mirroredRoots (eulerPositiveRoots k) (eulerHasZero k)) id := by
  rw [eulerRoots_eq_mirrored,eulerRootsFinset,
    nodal_image _ _ _ (isEulerRootEnum_eulerRoot k).strictMono.injective.injOn]
  exact (isEulerRootEnum_eulerRoot k).eq_nodal

/-- The equivalent gap condition in the positive Cayley coordinate. -/
def EulerianCayleyTwoStep : Prop :=
  ∀ (j : ℕ) {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b →
    (eulerC (j+2)).eval a = 0 → (eulerC (j+2)).eval b = 0 →
    (∀ x ∈ Ioo a b, (eulerC (j+2)).eval x ≠ 0) →
    ∃ x ∈ Ioo a b, (eulerC j).eval x = 0

private theorem eulerC_isRoot_iff_cayley {k : ℕ} {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (eulerC k).eval z = 0 ↔ (eulerOrd k).eval (cayleyValue z) = 0 := by
  have hn : 1+z ≠ 0 := by linarith only [hz.1]
  rw [eulerC_eval k hn, mul_eq_zero, cayleyValue, show z+1=1+z by ring]
  exact or_iff_right (pow_ne_zero _ hn)

private theorem cayleyValue_mem_negativeInterval {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    cayleyValue z ∈ Ioo (-1:ℝ) 0 := by
  refine ⟨?_, cayleyValue_negative ⟨by linarith only [hz.1],hz.2⟩⟩
  unfold cayleyValue
  apply (lt_div_iff₀ (by linarith only [hz.1])).mpr
  linarith only [hz.1]

private theorem cayleyValue_exists_inverse {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 0) :
    ∃ z ∈ Ioo (0:ℝ) 1, cayleyValue z=x := by
  let z := (1+x)/(1-x)
  have hden : 0 < 1-x := by linarith only [hx.2]
  have hz : 0 < z := div_pos (by linarith only [hx.1]) hden
  have hz1 : z < 1 := (div_lt_iff₀ hden).mpr (by linarith only [hx.2])
  refine ⟨z,⟨hz,hz1⟩,?_⟩
  unfold cayleyValue
  apply (div_eq_iff (by linarith only [hz])).mpr
  dsimp only [z]
  field_simp [hden.ne']
  ring

theorem eulerianCayleyTwoStep_of_prior (prior : EulerianTwoStepPrior) : EulerianCayleyTwoStep := by
  intro j a b ha hb hab haRoot hbRoot hfree
  have ha' : a ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [ha.1],ha.2⟩
  have hb' : b ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [hb.1],hb.2⟩
  have hinv (x : ℝ) (hx : x ∈ Ioo (cayleyValue a) (cayleyValue b)) :
      ∃ z ∈ Ioo a b, z ∈ Ioo (0:ℝ) 1 ∧ cayleyValue z = x := by
    obtain ⟨z,hz,he⟩ := cayleyValue_exists_inverse
      (show x ∈ Ioo (-1:ℝ) 0 from ⟨(cayleyValue_mem_negativeInterval ha).1.trans hx.1,
        hx.2.trans (cayleyValue_mem_negativeInterval hb).2⟩)
    have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [hz.1],hz.2⟩
    exact ⟨z,⟨(cayleyValue_strictMonoOn.lt_iff_lt ha' hz').mp (by simpa only [he] using hx.1),
      (cayleyValue_strictMonoOn.lt_iff_lt hz' hb').mp (by simpa only [he] using hx.2)⟩,hz,he⟩
  have hfreeOrd (x : ℝ) (hx : x ∈ Ioo (cayleyValue a) (cayleyValue b)) :
      (eulerOrd (j+2)).eval x ≠ 0 := by
    obtain ⟨z,haz,hz,he⟩ := hinv x hx
    exact fun h => hfree z haz ((eulerC_isRoot_iff_cayley hz).mpr (by rwa [he]))
  obtain ⟨x,hx,hroot⟩ := prior j (cayleyValue_mem_negativeInterval ha) (cayleyValue_mem_negativeInterval hb)
    (cayleyValue_strictMonoOn ha' hb' hab) ((eulerC_isRoot_iff_cayley ha).mp haRoot)
    ((eulerC_isRoot_iff_cayley hb).mp hbRoot) hfreeOrd
  obtain ⟨z,haz,hz,he⟩ := hinv x hx
  exact ⟨z,haz,(eulerC_isRoot_iff_cayley hz).mpr (by rwa [he])⟩

theorem no_grid_points_in_gap {n : ℕ} {a : Fin (n+1) → ℝ} (ha : StrictMono a)
    {i : Fin n} {x : ℝ} (hx : x ∈ Ioo (a i.castSucc) (a i.succ)) :
    x ∉ Finset.univ.image a := by
  intro h
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  have hlo : i.val < k.val := ha.lt_iff_lt.mp hx.1
  have hhi : k.val < i.val+1 := ha.lt_iff_lt.mp hx.2
  omega

/-- The Rolle interlacing makes a root of the larger Cayley Eulerian
polynomial disjoint from the smaller pole set. -/
theorem eulerC_next_root_not_mem {k : ℕ} {x : ℝ} (hx : (eulerC (k+1)).eval x = 0) :
    x ∉ eulerRootsFinset k := by
  intro h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  have hgap : eulerRoot k i ∈ Ioo (eulerRoot (k+1) i.castSucc) (eulerRoot (k+1) i.succ) :=
    eulerRoot_interlaces k i
  apply no_grid_points_in_gap (isEulerRootEnum_eulerRoot (k+1)).strictMono hgap
  exact mem_eulerRootsFinset.mpr hx

private theorem positive_root_bounds {k : ℕ} {x : ℝ} (hx : x ∈ eulerPositiveRoots k) :
    x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(mem_filter.mp hx).2, (eulerRootsFinset_mem_Ioo (mem_filter.mp hx).1).2⟩

/-- Sorted positive roots and their strict two-step interlacing. -/
theorem exists_positive_interlacing (two : EulerianCayleyTwoStep) (j : ℕ) :
    ∃ (a : Fin (j/2+1) → ℝ) (b : Fin (j/2) → ℝ),
      StrictInterlacing a b ∧ eulerPositiveRoots (j+2) = Finset.univ.image a ∧
        eulerPositiveRoots j = Finset.univ.image b := by
  have hcard : (eulerPositiveRoots (j+2)).card = j/2+1 := by
    rw [eulerPositiveRoots_card]
    omega
  let aa := (eulerPositiveRoots (j+2)).orderEmbOfFin hcard
  let a : Fin (j/2+1) → ℝ := aa
  have ha : StrictMono a := aa.strictMono
  have heq : Finset.univ.image a = eulerPositiveRoots (j+2) := image_orderEmbOfFin_univ _ _
  have ha_root (i : Fin (j/2+1)) : a i ∈ eulerPositiveRoots (j+2) := orderEmbOfFin_mem _ _ _
  have hgap (i : Fin (j/2)) :
      ∃ x ∈ Ioo (a i.castSucc) (a i.succ), (eulerC j).eval x = 0 := by
    apply two j (positive_root_bounds (ha_root i.castSucc)) (positive_root_bounds (ha_root i.succ))
      (ha Fin.castSucc_lt_succ) ((mem_eulerPositiveRoots.mp (ha_root i.castSucc)).2)
      ((mem_eulerPositiveRoots.mp (ha_root i.succ)).2)
    intro x hx he
    apply no_grid_points_in_gap ha hx
    rw [heq]
    exact mem_eulerPositiveRoots.mpr
      ⟨(positive_root_bounds (ha_root i.castSucc)).1.trans hx.1,he⟩
  choose b hb hbroot using hgap
  have hinter : StrictInterlacing a b := ⟨ha,hb⟩
  refine ⟨a,b,hinter,heq.symm,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem_eulerPositiveRoots.mpr
      ⟨(positive_root_bounds (ha_root i.castSucc)).1.trans (hb i).1,hbroot i⟩
  · rw [eulerPositiveRoots_card,
      card_image_of_injective _ hinter.strictMono_right.injective,card_univ,Fintype.card_fin]

/-- The actual Eulerian spectral data at every separating root. The
two-step condition is the only input beyond the checked Eulerian theory. -/
theorem exists_eulerian_paired {j : ℕ} (two : EulerianCayleyTwoStep) :
    ∃ A : PairedResidues ((j:ℝ)+3), ∃ c : ℝ, c ≠ 0 ∧
      eulerC (j+2) = C c * Lagrange.nodal (mirroredRoots A.poles A.hasZero) id ∧
      ∀ r : ℝ, (eulerC (j+3)).eval r = 0 →
        r ∉ mirroredRoots A.poles A.hasZero ∧
          (eulerC (j+1)).eval r / (eulerC (j+2)).eval r = A.ratioQ r ∧
          (eulerC j).eval r / (eulerC (j+2)).eval r = A.ratioR r := by
  obtain ⟨u,v,htwo,hu,hv⟩ := exists_positive_interlacing two j
  have hcon : StrictInterlacing (eulerRoot (j+2)) (eulerRoot (j+1)) :=
    ⟨(isEulerRootEnum_eulerRoot _).strictMono,eulerRoot_interlaces (j+1)⟩
  have hcenter : eulerHasZero j = eulerHasZero (j+2) := by
    simp only [eulerHasZero,show (j+2)%2=j%2 by omega]
  have hP := eulerC_eq_mirrored_nodal (j+2)
  have hQ := (isEulerRootEnum_eulerRoot (j+1)).eq_nodal
  have hR := eulerC_eq_mirrored_nodal j
  rw [hcenter] at hR
  have hcard : (mirroredRoots (eulerPositiveRoots (j+2)) (eulerHasZero (j+2))).card = j+3-1 := by
    rw [eulerRoots_eq_mirrored,eulerRootsFinset_card]
    omega
  have hpar (x : ℝ) : (eulerC (j+1)).eval (-x) = (-1 : ℝ)^(j+3-2)*(eulerC (j+1)).eval x := by
    simpa only [show j+3-2=j+1 by omega] using eulerC_eval_neg (j+1) x
  have hpack := pairedResidues_of_interlaced_factorizations (m := j+3) (by omega)
    (fun x hx => (positive_root_bounds hx).1) (fun x hx => (positive_root_bounds hx).2)
    (eulerRoots_eq_mirrored (j+2)) hu hv hcon htwo hP hQ hR hcard hpar
  rw [show ((j+3:ℕ):ℝ) = (j:ℝ)+3 by norm_num] at hpack
  obtain ⟨A,hAf,hAr,_⟩ := hpack
  refine ⟨A,((j+3).factorial:ℝ),by exact_mod_cast Nat.factorial_ne_zero _,hAf,fun r hr => ?_⟩
  have hn : r ∉ mirroredRoots A.poles A.hasZero := by
    intro hm
    apply eulerC_next_root_not_mem (k := j+2) hr
    apply mem_eulerRootsFinset.mpr
    rw [hAf,eval_mul,eval_C,Lagrange.eval_nodal,Finset.prod_eq_zero hm (by simp),mul_zero]
  exact ⟨hn,hAr r (fun x hx he => hn (he.symm ▸ hx))⟩

#print axioms eulerianCayleyTwoStep_of_prior
#print axioms exists_eulerian_paired

end KiwiLean.Wave56_7
