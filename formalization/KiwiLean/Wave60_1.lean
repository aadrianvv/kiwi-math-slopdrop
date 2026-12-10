module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Wave 60.1: finite-grid Jensen stability. -/
namespace KiwiLean.Wave60_1

open Finset

def MidpointBound (N : ℕ) (u : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ a j b : ℕ, a ≤ N → j ≤ N → b ≤ N → a + b = 2*j →
    |u j - (u a + u b) / 2| ≤ ε

/-- Subtracting a line preserves the endpoint-midpoint tests. -/
theorem midpoint_sub_line {N : ℕ} {u : ℕ → ℝ} {ε : ℝ}
    (hu : MidpointBound N u ε) (s t : ℝ) :
    MidpointBound N (fun i => u i - (s * i + t)) ε := by
  intro a j b ha hj hb h
  have hc : (a : ℝ) + (b : ℝ) = 2 * (j : ℝ) := by exact_mod_cast h
  have hs : s * (a : ℝ) + s * (b : ℝ) = 2 * (s * (j : ℝ)) := by
    calc
      _ = s * ((a : ℝ) + (b : ℝ)) := by ring
      _ = _ := by rw [hc]; ring
  have eq : (u j - (s * (j : ℝ) + t)) -
      ((u a - (s * (a : ℝ) + t)) + (u b - (s * (b : ℝ) + t))) / 2 =
        u j - (u a + u b) / 2 := by linarith
  rw [eq]
  exact hu a j b ha hj hb h

/-- Maximum principle for a finite interval, with the two endpoint values zero. -/
theorem endpoint_bound {N a b : ℕ} {u : ℕ → ℝ} {ε : ℝ}
    (hu : MidpointBound N u ε)
    (hab : a ≤ b) (hbN : b ≤ N) (ha : u a = 0) (hb : u b = 0) :
    ∀ j, a ≤ j → j ≤ b → |u j| ≤ 2*ε := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) (fun j => |u j|)
    ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hkb := Finset.mem_Icc.mp hk
  have hupper : |u k| ≤ 2*ε := by
    by_cases h : 2*k ≤ a+b
    · let c := 2*k-a
      have hac : a ≤ c := by dsimp [c]; omega
      have hcb : c ≤ b := by dsimp [c]; omega
      have hac' : a+c = 2*k := by dsimp [c]; omega
      have hm := hu a k c (by omega) (by omega) (by omega) hac'
      have hmc := hmax c (Finset.mem_Icc.mpr ⟨hac, hcb⟩)
      simp only [ha, zero_add] at hm
      have h1 := (abs_le.mp hm).1
      have h2 := (abs_le.mp hm).2
      have h3 := (abs_le.mp hmc).1
      have h4 := (abs_le.mp hmc).2
      rcases le_total 0 (u k) with hh | hh
      · rw [abs_of_nonneg hh] at *
        linarith
      · rw [abs_of_nonpos hh] at *
        linarith
    · let c := 2*k-b
      have hac : a ≤ c := by dsimp [c]; omega
      have hcb : c ≤ b := by dsimp [c]; omega
      have hcb' : c+b = 2*k := by dsimp [c]; omega
      have hm := hu c k b (by omega) (by omega) hbN hcb'
      have hmc := hmax c (Finset.mem_Icc.mpr ⟨hac, hcb⟩)
      simp only [hb, add_zero] at hm
      have h1 := (abs_le.mp hm).1
      have h2 := (abs_le.mp hm).2
      have h3 := (abs_le.mp hmc).1
      have h4 := (abs_le.mp hmc).2
      rcases le_total 0 (u k) with hh | hh
      · rw [abs_of_nonneg hh] at *
        linarith
      · rw [abs_of_nonpos hh] at *
        linarith
  intro j hj hj'
  exact (hmax j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)).trans hupper

/-- On an ordered triple, shift the endpoint line by half the middle residual. -/
theorem ordered_triple {N a j b : ℕ} {u : ℕ → ℝ} {ε : ℝ}
    (hu : MidpointBound N u ε) (haj : a < j) (hjb : j < b) (hbN : b ≤ N) :
    ∃ p : ℝ × ℝ, |u a - (p.1 * (a : ℝ) + p.2)| ≤ ε ∧
      |u j - (p.1 * (j : ℝ) + p.2)| ≤ ε ∧ |u b - (p.1 * (b : ℝ) + p.2)| ≤ ε := by
  let s := (u b-u a) / ((b : ℝ) - (a : ℝ))
  let t := u a - s * (a : ℝ)
  let r (i : ℕ) := u i - (s * (i : ℝ) + t)
  have ha : r a = 0 := by dsimp [r, t]; ring
  have hb : r b = 0 := by
    have hne : (b : ℝ) - (a : ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (haj.trans hjb).ne.symm)
    dsimp [r, t, s]
    field_simp
    ring
  have hj := endpoint_bound (midpoint_sub_line hu s t) (haj.le.trans hjb.le) hbN ha hb j haj.le hjb.le
  let shift := r j / 2
  have hshift : |shift| ≤ ε := by
    rw [abs_le] at hj ⊢
    dsimp [shift]
    constructor <;> linarith
  refine ⟨(s,t+shift), ?_, ?_, ?_⟩
  · have eq : u a-(s*(a:ℝ)+(t+shift)) = -shift := by dsimp [r] at ha; linarith
    simpa [eq] using hshift
  · have eq : u j-(s*(j:ℝ)+(t+shift)) = shift := by dsimp [shift,r]; ring
    simpa [eq] using hshift
  · have eq : u b-(s*(b:ℝ)+(t+shift)) = -shift := by dsimp [r] at hb; linarith
    simpa [eq] using hshift

theorem affine_approximation {N : ℕ} {u : ℕ → ℝ} {ε : ℝ}
    (hN : 2 ≤ N) (hu : MidpointBound N u ε) :
    ∃ s t : ℝ, ∀ i : ℕ, i ≤ N → |u i - (s * (i : ℝ) + t)| ≤ ε := by
  let eval (i : ℕ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
    (i : ℝ) • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  let strip (i : ℕ) : Set (ℝ × ℝ) := eval i ⁻¹' Set.Icc (u i - ε) (u i + ε)
  have membership (i : ℕ) (p : ℝ × ℝ) :
      p ∈ strip i ↔ |u i - (p.1 * (i : ℝ) + p.2)| ≤ ε := by
    simp [strip, eval, abs_le, mul_comm]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  let I := Finset.Icc 0 N
  have dim : Module.finrank ℝ (ℝ × ℝ) + 1 = 3 := by simp [Module.finrank_prod]
  have hcard : Module.finrank ℝ (ℝ × ℝ) + 1 ≤ I.card := by
    rw [dim]
    simp [I]
    omega
  have hc : ∀ i ∈ I, Convex ℝ (strip i) :=
    fun i _ => (convex_Icc _ _).linear_preimage (eval i)
  have hthree : ∀ J ⊆ I, J.card = Module.finrank ℝ (ℝ × ℝ) + 1 →
      (⋂ i ∈ J, strip i).Nonempty := by
    intro J hJI hJ
    rw [dim, Finset.card_eq_three] at hJ
    obtain ⟨a,j,b,haj,hab,hjb,rfl⟩ := hJ
    have bound (i : ℕ) (hi : i ∈ ({a,j,b} : Finset ℕ)) : i ≤ N :=
      (Finset.mem_Icc.mp (hJI hi)).2
    have fit (x y z : ℕ) (hxy : x < y) (hyz : y < z)
        (hx : x ∈ ({a,j,b} : Finset ℕ)) (hy : y ∈ ({a,j,b} : Finset ℕ))
        (hz : z ∈ ({a,j,b} : Finset ℕ))
        (cover : ∀ i ∈ ({a,j,b} : Finset ℕ), i = x ∨ i = y ∨ i = z) :
        (⋂ i ∈ ({a,j,b} : Finset ℕ), strip i).Nonempty := by
      obtain ⟨p,hp₁,hp₂,hp₃⟩ := ordered_triple hu hxy hyz (bound z hz)
      refine ⟨p, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
      rcases cover i hi with rfl | rfl | rfl
      · exact (membership _ _).mpr hp₁
      · exact (membership _ _).mpr hp₂
      · exact (membership _ _).mpr hp₃
    have ma : a ∈ ({a,j,b} : Finset ℕ) := by simp
    have mj : j ∈ ({a,j,b} : Finset ℕ) := by simp
    have mb : b ∈ ({a,j,b} : Finset ℕ) := by simp
    have parts (i : ℕ) (hi : i ∈ ({a,j,b} : Finset ℕ)) : i = a ∨ i = j ∨ i = b := by
      simpa only [mem_insert, mem_singleton] using hi
    by_cases h₁ : a < j <;> by_cases h₂ : j < b <;> by_cases h₃ : a < b
    all_goals
      first
      | omega
      | exact fit a j b (by omega) (by omega) ma mj mb parts
      | exact fit a b j (by omega) (by omega) ma mb mj (fun i hi => by have := parts i hi; tauto)
      | exact fit j a b (by omega) (by omega) mj ma mb (fun i hi => by have := parts i hi; tauto)
      | exact fit j b a (by omega) (by omega) mj mb ma (fun i hi => by have := parts i hi; tauto)
      | exact fit b a j (by omega) (by omega) mb ma mj (fun i hi => by have := parts i hi; tauto)
      | exact fit b j a (by omega) (by omega) mb mj ma (fun i hi => by have := parts i hi; tauto)
  obtain ⟨p,hp⟩ := Convex.helly_theorem hcard hc hthree
  exact ⟨p.1,p.2,fun i hi => (membership i p).mp
    (Set.mem_iInter.mp (Set.mem_iInter.mp hp i) (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩))⟩

/-- The integer witness on the grid with denominator 256. -/
def witness (i : ℕ) : ℤ :=
  if i = 0 ∨ i = 255 then 0 else if i < 255 ∧ i % 5 = 0 then 2 else 1

theorem witness_scaled_defect {a j b : ℕ} (ha : a ≤ 256) (hb : b ≤ 256)
    (hmid : a+b = 2*j) : |2 * witness j - (witness a + witness b)| ≤ 2 := by
  unfold witness
  rw [abs_le]
  split_ifs <;> omega

theorem witness_midpoint_bound : MidpointBound 256 (fun i => (witness i : ℝ)) 1 := by
  intro a j b ha _ hb ht
  obtain ⟨hl,hh⟩ := abs_le.mp (witness_scaled_defect ha hb ht)
  have hl' : (-2 : ℝ) ≤ 2*(witness j : ℝ)-((witness a : ℝ)+(witness b : ℝ)) := by exact_mod_cast hl
  have hh' : 2*(witness j : ℝ)-((witness a : ℝ)+(witness b : ℝ)) ≤ 2 := by exact_mod_cast hh
  rw [abs_le]
  constructor <;> linarith

theorem witness_sharp (ε : ℝ) (hε : ε < 1) :
    ¬ ∃ s t : ℝ, ∀ i : ℕ, i ≤ 256 → |(witness i : ℝ) - (s * (i : ℝ) + t)| ≤ ε := by
  rintro ⟨s,t,h⟩
  have z₀ := (abs_le.mp (h 0 (by decide))).1
  have z₅ := (abs_le.mp (h 5 (by decide))).2
  have z₂₅₅ := (abs_le.mp (h 255 (by decide))).1
  norm_num [witness] at z₀ z₅ z₂₅₅
  linarith

/-- Sharp normalized stability constant 1 at denominator 256:
all inputs of defect at most 1 admit error 1, but a specific input admits
no affine approximation with error less than 1. Rescale by the defect to
recover the homogeneous statement. -/
theorem sharp_jensen_256 :
    (∀ u : ℕ → ℝ, MidpointBound 256 u 1 →
      ∃ s t : ℝ, ∀ i : ℕ, i ≤ 256 → |u i - (s * (i : ℝ) + t)| ≤ 1) ∧
    (∃ u : ℕ → ℝ, MidpointBound 256 u 1 ∧ ∀ ε : ℝ, ε < 1 →
      ¬ ∃ s t : ℝ, ∀ i : ℕ, i ≤ 256 → |u i - (s * (i : ℝ) + t)| ≤ ε) :=
  ⟨fun _ hu => affine_approximation (by decide) hu,
    ⟨fun i => (witness i : ℝ), witness_midpoint_bound, witness_sharp⟩⟩

/-- The witness has defect exactly one, attained at the midpoint of 0 and 10. -/
theorem witness_defect_eq_one :
    |(witness 5 : ℝ) - ((witness 0 : ℝ) + (witness 10 : ℝ))/2| = 1 := by
  norm_num [witness]

/-- TheoremDB P2550 in the original coordinates i/256. The upper bound
holds at every allowed defect, and the witness attains defect one. -/
theorem sharp_dyadic_jensen_256 :
    (∀ (u : ℕ → ℝ) (ε : ℝ), MidpointBound 256 u ε →
      ∃ s t : ℝ, ∀ i : ℕ, i ≤ 256 → |u i - (s * ((i : ℝ)/256) + t)| ≤ ε) ∧
    (∃ u : ℕ → ℝ, MidpointBound 256 u 1 ∧ |u 5 - (u 0 + u 10)/2| = 1 ∧
      ∀ ε : ℝ, ε < 1 → ¬ ∃ s t : ℝ, ∀ i : ℕ, i ≤ 256 →
        |u i - (s * ((i : ℝ)/256) + t)| ≤ ε) := by
  constructor
  · intro u ε hu
    obtain ⟨s,t,fit⟩ := affine_approximation (by decide : 2 ≤ 256) hu
    refine ⟨256*s,t,fun i hi => ?_⟩
    have eq : (256*s)*((i : ℝ)/256) = s * (i : ℝ) := by ring
    rw [eq]
    exact fit i hi
  · refine ⟨fun i => (witness i : ℝ), witness_midpoint_bound,
      witness_defect_eq_one, fun ε he h => witness_sharp ε he ?_⟩
    obtain ⟨s,t,fit⟩ := h
    refine ⟨s/256,t,fun i hi => ?_⟩
    have eq : (s/256)*(i : ℝ) = s * ((i : ℝ)/256) := by ring
    rw [eq]
    exact fit i hi

#print axioms endpoint_bound
#print axioms affine_approximation
#print axioms sharp_jensen_256
#print axioms sharp_dyadic_jensen_256

end KiwiLean.Wave60_1
