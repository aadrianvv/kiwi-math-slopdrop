import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite Dirichlet-equation proof of the additive-reversibilization hitting
bound in S0001, §1. It uses no flow theorem or path-probability estimates.
All rates below are stationary-mass-weighted. Diagonal weights may be zero
(or any nonnegative value, as they do not affect the equations or cuts).
-/

open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def cutCapacity (a : V → V → ℝ) (A : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ z ∈ Aᶜ, a x z

def mass (w : V → ℝ) (A : Finset V) : ℝ :=
  ∑ x ∈ A, w x

def balanced (a : V → V → ℝ) : Prop :=
  ∀ x, (∑ z, a x z) = ∑ z, a z x

def dirichlet (a : V → V → ℝ) (w h : V → ℝ) (y : V) : Prop :=
  h y = 0 ∧ ∀ x ≠ y, (∑ z, a x z * (h x - h z)) = w x

def symmetricPart (a : V → V → ℝ) (x z : V) : ℝ :=
  (a x z + a z x) / 2

lemma sum_split (f : V → ℝ) (A : Finset V) :
    (∑ x, f x) = (∑ x ∈ A, f x) + ∑ x ∈ Aᶜ, f x := by
  rw [Finset.sum_add_sum_compl A]

lemma cutCapacity_compl (a : V → V → ℝ) (A : Finset V)
    (hb : balanced a) : cutCapacity a A = cutCapacity a Aᶜ := by
  have hh : (∑ x ∈ A, ∑ z, a x z) = ∑ x ∈ A, ∑ z, a z x := by
    exact Finset.sum_congr rfl fun x _ ↦ hb x
  simp_rw [sum_split (A := A), Finset.sum_add_distrib] at hh
  have hi : (∑ x ∈ A, ∑ z ∈ A, a z x) = ∑ x ∈ A, ∑ z ∈ A, a x z :=
    Finset.sum_comm
  have ho : (∑ x ∈ A, ∑ z ∈ Aᶜ, a z x) = ∑ x ∈ Aᶜ, ∑ z ∈ A, a x z :=
    Finset.sum_comm
  rw [hi, ho] at hh
  unfold cutCapacity
  rw [compl_compl]
  linarith

lemma symm_capacity (a : V → V → ℝ) (A : Finset V) (hb : balanced a) :
    cutCapacity (symmetricPart a) A = cutCapacity a A := by
  have ho : (∑ x ∈ A, ∑ z ∈ Aᶜ, a z x) = ∑ x ∈ Aᶜ, ∑ z ∈ A, a x z :=
    Finset.sum_comm
  unfold cutCapacity symmetricPart
  simp_rw [add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  rw [ho]
  have hc := cutCapacity_compl a A hb
  unfold cutCapacity at hc
  rw [compl_compl] at hc
  rw [← hc]
  ring

lemma weighted_flux_identity (a : V → V → ℝ) (h : V → ℝ)
    (A : Finset V) (hb : balanced a) :
    (∑ x ∈ A, ∑ z, a x z * (h x - h z)) =
      (∑ x ∈ Aᶜ, ∑ z ∈ A, a x z * h z) -
        ∑ x ∈ A, ∑ z ∈ Aᶜ, a x z * h z := by
  classical
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have he : (∑ x ∈ A, ∑ z, a x z * h x) =
      ∑ x ∈ A, ∑ z, a z x * h x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul, ← Finset.sum_mul, hb x]
  rw [he]
  simp_rw [sum_split (A := A), Finset.sum_add_distrib]
  have hi : (∑ x ∈ A, ∑ z ∈ A, a z x * h x) =
      ∑ x ∈ A, ∑ z ∈ A, a x z * h z := Finset.sum_comm
  have ho : (∑ x ∈ A, ∑ z ∈ Aᶜ, a z x * h x) =
      ∑ x ∈ Aᶜ, ∑ z ∈ A, a x z * h z := Finset.sum_comm
  rw [hi, ho]
  ring

lemma weighted_flux_bound (a : V → V → ℝ) (w h : V → ℝ) (y : V)
    (A : Finset V) (hy : y ∉ A) (ha : ∀ x z, 0 ≤ a x z)
    (hb : balanced a) (H : ℝ) (h0 : ∀ x, 0 ≤ h x) (hH : ∀ x, h x ≤ H)
    (hd : dirichlet a w h y) :
    mass w A ≤ H * cutCapacity a A := by
  have he : mass w A = ∑ x ∈ A, ∑ z, a x z * (h x - h z) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro x hx
    exact (hd.2 x (fun e ↦ hy (e ▸ hx))).symm
  rw [he, weighted_flux_identity a h A hb]
  have hnonneg : 0 ≤ ∑ x ∈ A, ∑ z ∈ Aᶜ, a x z * h z := by
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (ha x z) (h0 z)
  have hin : (∑ x ∈ Aᶜ, ∑ z ∈ A, a x z * h z) ≤ H * cutCapacity a Aᶜ := by
    unfold cutCapacity
    rw [compl_compl]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ by
      rw [mul_comm H]
      exact mul_le_mul_of_nonneg_left (hH z) (ha x z)
  rw [← cutCapacity_compl a A hb] at hin
  linarith

lemma cut_lower (a : V → V → ℝ) (w : V → ℝ) (hsum : ∑ x, w x = 1)
    (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a)
    (H : ℝ) (_hHpos : 0 < H)
    (h : V → V → ℝ) (h0 : ∀ y x, 0 ≤ h y x)
    (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y)
    (A : Finset V) (hne : A.Nonempty) (hcp : Aᶜ.Nonempty) :
    1 ≤ 2 * H * cutCapacity (symmetricPart a) A := by
  rw [symm_capacity a A hb]
  have hm : mass w A + mass w Aᶜ = 1 := by
    unfold mass
    rw [← sum_split w A, hsum]
  by_cases hh : 1 / 2 ≤ mass w A
  · obtain ⟨y, hy⟩ := hcp
    have hh' := weighted_flux_bound a w (h y) y A (by simpa using hy)
      ha hb H (h0 y) (hH y) (hd y)
    linarith
  · obtain ⟨y, hy⟩ := hne
    have hh' := weighted_flux_bound a w (h y) y Aᶜ (by simpa using hy)
      ha hb H (h0 y) (hH y) (hd y)
    rw [← cutCapacity_compl a A hb] at hh'
    push Not at hh
    linarith

lemma symm_flux_identity (a : V → V → ℝ) (h : V → ℝ)
    (A : Finset V) (hs : ∀ x z, a x z = a z x) :
    (∑ x ∈ A, ∑ z, a x z * (h x - h z)) =
      ∑ x ∈ A, ∑ z ∈ Aᶜ, a x z * (h x - h z) := by
  classical
  have hb : balanced a := fun x ↦ Finset.sum_congr rfl fun z _ ↦ hs x z
  rw [weighted_flux_identity a h A hb]
  have hi : (∑ x ∈ Aᶜ, ∑ z ∈ A, a x z * h z) =
      ∑ x ∈ A, ∑ z ∈ Aᶜ, a x z * h x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [hs z x]
  rw [hi]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma drop_le_of_cut (c : V → V → ℝ) (w h : V → ℝ) (y : V)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hc : ∀ x z, 0 ≤ c x z) (hcs : ∀ x z, c x z = c z x)
    (hd : dirichlet c w h y) (B : ℝ) (hB : 0 < B)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 1 ≤ B * cutCapacity c A)
    (x : V) (hx : 0 < h x) :
    ∃ z, h z < h x ∧ h x - h z ≤ B := by
  classical
  let A : Finset V := univ.filter (fun v ↦ h x ≤ h v)
  have hy : y ∉ A := by simp [A, hd.1, not_le.mpr hx]
  have hxn : x ∈ A := by simp [A]
  have hne : A.Nonempty := ⟨x, hxn⟩
  have hcp : Aᶜ.Nonempty := ⟨y, by simpa using hy⟩
  obtain ⟨z, hzmem, hzmax⟩ := Finset.exists_max_image (Aᶜ) h hcp
  have hz : h z < h x := by
    have hz' : z ∉ A := by simpa using hzmem
    simpa [A, not_le] using hz'
  refine ⟨z, hz, ?_⟩
  have hm : mass w A ≤ 1 := by
    unfold mass
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ ↦ hw x
  have he : mass w A = ∑ v ∈ A, ∑ u ∈ Aᶜ, c v u * (h v - h u) := by
    unfold mass
    rw [← symm_flux_identity c h A hcs]
    exact Finset.sum_congr rfl fun v hv ↦ (hd.2 v (fun e ↦ hy (e ▸ hv))).symm
  have hflux : cutCapacity c A * (h x - h z) ≤ mass w A := by
    rw [he]
    unfold cutCapacity
    simp_rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro u hu
    have hv' : h x ≤ h v := by simpa [A] using hv
    exact mul_le_mul_of_nonneg_left (by linarith [hzmax u hu]) (hc v u)
  have hh := hcut A hne hcp
  by_contra! hbad
  have hcap : 0 < cutCapacity c A := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB) hn
    linarith
  have := mul_lt_mul_of_pos_left hbad hcap
  linarith

omit [DecidableEq V] in
lemma bounded_by_lower_count (h : V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (_h0 : ∀ x, 0 ≤ h x)
    (hdrop : ∀ x, 0 < h x → ∃ z, h z < h x ∧ h x - h z ≤ B) :
    ∀ x, h x ≤ B * ((univ.filter (fun v ↦ h v < h x)).card : ℝ) := by
  classical
  let K : V → ℕ := fun x ↦ (univ.filter (fun v ↦ h v < h x)).card
  intro x
  change h x ≤ B * (K x : ℝ)
  induction x using WellFounded.induction (measure (fun x : V ↦ K x)).wf with
  | h x ih =>
    by_cases hpos : 0 < h x
    · obtain ⟨z, hz, hzB⟩ := hdrop x hpos
      have hlt : K z < K x := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.trans hz
        · intro he
          have hg : z ∈ univ.filter (fun v ↦ h v < h x) := by simp [hz]
          rw [← he] at hg
          simp at hg
      have hi := ih z hlt
      have hcount : (K z : ℝ) + 1 ≤ (K x : ℝ) := by exact_mod_cast hlt
      have hmul := mul_le_mul_of_nonneg_left hcount hB
      linarith
    · exact le_trans (le_of_not_gt hpos) (mul_nonneg hB (Nat.cast_nonneg _))

/-- The asserted comparison, improved by a factor four relative to the prose
    constant, for finite balanced stationary flows and their Dirichlet solutions. -/
theorem symm_dirichlet_hitting_bound (a : V → V → ℝ) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a)
    (H : ℝ) (hHpos : 0 < H)
    (h hs : V → V → ℝ) (h0 : ∀ y x, 0 ≤ h y x)
    (hH : ∀ y x, h y x ≤ H) (hd : ∀ y, dirichlet a w (h y) y)
    (hs0 : ∀ y x, 0 ≤ hs y x)
    (hsd : ∀ y, dirichlet (symmetricPart a) w (hs y) y) :
    ∀ y x, hs y x ≤ 2 * H * ((Fintype.card V : ℝ) - 1) := by
  intro y x
  have hh : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      1 ≤ (2 * H) * cutCapacity (symmetricPart a) A :=
    cut_lower a w hsum ha hb H hHpos h h0 hH hd
  have hsm : ∀ x z, 0 ≤ symmetricPart a x z := by
    intro x z
    unfold symmetricPart
    exact div_nonneg (add_nonneg (ha x z) (ha z x)) (by norm_num)
  have hsym : ∀ x z, symmetricPart a x z = symmetricPart a z x := by
    intro x z
    unfold symmetricPart
    ring
  have hh1 : 0 < 2 * H := by positivity
  have hdrop := drop_le_of_cut (symmetricPart a) w (hs y) y hw hsum hsm hsym (hsd y)
    (2 * H) hh1 hh
  have hbound := bounded_by_lower_count (hs y) (2 * H) hh1.le (hs0 y) hdrop x
  have hlt : (univ.filter (fun v ↦ hs y v < hs y x)).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hx : x ∈ (univ : Finset V) := mem_univ x
    rw [← he] at hx
    simp at hx
  have hcl : ((univ.filter (fun v ↦ hs y v < hs y x)).card : ℝ) ≤
      (Fintype.card V : ℝ) - 1 := by
    have : ((univ.filter (fun v ↦ hs y v < hs y x)).card : ℝ) + 1 ≤
        (Fintype.card V : ℝ) := by exact_mod_cast hlt
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hcl hh1.le)
end KiwiLean.S0001.Cut
