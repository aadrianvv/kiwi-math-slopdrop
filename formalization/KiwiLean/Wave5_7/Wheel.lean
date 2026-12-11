import KiwiLean.Wave5_7.Potential
import KiwiLean.Wave5_7.Rim

namespace KiwiLean.Wave5_7

open SimpleGraph

abbrev WheelV (d : ℕ) := Unit ⊕ (Fin (8*d) × Fin d)
def hub (d : ℕ) : WheelV d := .inl ()
def spoke (i : Fin (8*d)) (q : Fin d) : WheelV d := .inr (i,q)

inductive WheelStep (d : ℕ) : WheelV d → WheelV d → Prop
  | start (i : Fin (8*d)) (q : Fin d) (h : q.val = 0) : WheelStep d (hub d) (spoke i q)
  | radial (i : Fin (8*d)) (q r : Fin d) (h : q.val+1 = r.val) : WheelStep d (spoke i q) (spoke i r)
  | rim (i j : Fin (8*d)) (q : Fin d) (hQ : q.val+1 = d) (h : rimAdj (8*d) i.val j.val) :
      WheelStep d (spoke i q) (spoke j q)

theorem WheelStep.ne {d : ℕ} {a b : WheelV d} (h : WheelStep d a b) : a ≠ b := by
  intro he
  cases h with
  | start => simp [hub,spoke] at he
  | radial i q r h =>
    have H : q.val = r.val := congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj he))
    omega
  | rim i j q _ h =>
    have H : i.val = j.val := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj he))
    unfold rimAdj at h
    have hh := i.isLt
    omega

def wheel (d : ℕ) : SimpleGraph (WheelV d) where
  Adj a b := WheelStep d a b ∨ WheelStep d b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.ne rfl)⟩

def spread {d : ℕ} (i j : Fin (8*d)) : ℤ := (rimDist (8*d) i.val j.val : ℤ) - 2*d

def wheelPotential {d : ℕ} (i : Fin (8*d)) : WheelV d → ℤ
  | .inl _ => 0
  | .inr (j,q) => (q.val+1 : ℤ) * spread i j

theorem spread_bounds {d : ℕ} (i j : Fin (8*d)) :
    -(2*d : ℤ) ≤ spread i j ∧ spread i j ≤ 2*d := by
  have H := rimDist_bound i.isLt j.isLt
  have h0 : 0 ≤ (rimDist (8*d) i.val j.val : ℤ) := by positivity
  unfold spread
  omega

theorem spread_self {d : ℕ} (i : Fin (8*d)) : spread i i = -(2*d : ℤ) := by
  have H := (rimDist_zero i.isLt i.isLt).mpr rfl
  simp [spread,H]

theorem spread_min_iff {d : ℕ} (i j : Fin (8*d)) : spread i j = -(2*d : ℤ) ↔ j = i := by
  constructor
  · intro h
    have H : rimDist (8*d) i.val j.val = 0 := by unfold spread at h; omega
    exact Fin.ext ((rimDist_zero i.isLt j.isLt).mp H)
  · rintro rfl
    exact spread_self _

theorem spread_rim_step {d : ℕ} {i j : Fin (8*d)} (a : Fin (8*d))
    (h : rimAdj (8*d) i.val j.val) :
    -(1 : ℤ) ≤ spread a j - spread a i ∧ spread a j - spread a i ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := rimDist_lipschitz a.isLt i.isLt j.isLt h
  unfold spread
  omega

theorem wheelStep_bounds {d : ℕ} (i : Fin (8*d)) {a b : WheelV d}
    (h : WheelStep d a b) :
    -(2*d : ℤ) ≤ wheelPotential i b - wheelPotential i a ∧
      wheelPotential i b - wheelPotential i a ≤ 2*d := by
  cases h with
  | start j q h => simpa [wheelPotential,hub,spoke,h] using spread_bounds i j
  | radial j q r h =>
    have hh : (r.val : ℤ) = q.val + 1 := by exact_mod_cast h.symm
    change -(2*d : ℤ) ≤ (r.val+1)*spread i j - (q.val+1)*spread i j ∧
      (r.val+1)*spread i j - (q.val+1)*spread i j ≤ 2*d
    rw [hh,show ((q.val:ℤ)+1+1)*spread i j - (q.val+1)*spread i j = spread i j by ring]
    exact spread_bounds i j
  | rim j l q hq h =>
    have hh : (q.val+1 : ℤ) = d := by exact_mod_cast hq
    change -(2*d : ℤ) ≤ (q.val+1)*spread i l - (q.val+1)*spread i j ∧
      (q.val+1)*spread i l - (q.val+1)*spread i j ≤ 2*d
    rw [hh,← mul_sub]
    obtain ⟨h₁,h₂⟩ := spread_rim_step i h
    constructor
    · have H := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg d)
      linarith
    · have H := mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg d)
      linarith

theorem wheel_adj_potential {d : ℕ} (i : Fin (8*d)) {a b : WheelV d} (h : (wheel d).Adj a b) :
    wheelPotential i b - wheelPotential i a ≤ (2*d : ℤ) := by
  rcases h with h | h
  · exact (wheelStep_bounds i h).2
  · have H := (wheelStep_bounds i h).1
    linarith

theorem wheel_rim_not_tight {d : ℕ} (a : Fin (8*d)) {i j : Fin (8*d)} {q : Fin d}
    (hq : q.val+1 = d) (h : rimAdj (8*d) i.val j.val) :
    -(2*d : ℤ) < wheelPotential a (spoke j q) - wheelPotential a (spoke i q) ∧
      wheelPotential a (spoke j q) - wheelPotential a (spoke i q) < 2*d := by
  have hh : (q.val+1 : ℤ) = d := by exact_mod_cast hq
  have hp : (0 : ℤ) < d := by exact_mod_cast (Nat.zero_lt_of_lt q.isLt)
  change -(2*d : ℤ) < (q.val+1)*spread a j - (q.val+1)*spread a i ∧
    (q.val+1)*spread a j - (q.val+1)*spread a i < 2*d
  rw [hh,← mul_sub]
  obtain ⟨h₁,h₂⟩ := spread_rim_step a h
  have H := mul_le_mul_of_nonneg_left h₁ hp.le
  have J := mul_le_mul_of_nonneg_left h₂ hp.le
  constructor <;> linarith

def spokeCut {d : ℕ} (i : Fin (8*d)) (q : Fin d) : WheelV d → Bool
  | .inl _ => true
  | .inr (j,r) => !decide (i = j ∧ q.val ≤ r.val)

def spokeEdge {d : ℕ} (i : Fin (8*d)) (q : Fin d) : Sym2 (WheelV d) :=
  if q.val = 0 then s(spoke i q,hub d)
  else s(spoke i q,spoke i ⟨q.val-1,by omega⟩)

theorem spokeEdge_tight_cut {d : ℕ} (i : Fin (8*d)) (threshold : Fin d) {a b : WheelV d}
    (h : (wheel d).Adj a b) (ht : wheelPotential i b - wheelPotential i a = (2*d : ℤ))
    (ha : spokeCut i threshold a = false) (hb : spokeCut i threshold b = true) :
    s(a,b) = spokeEdge i threshold := by
  rcases h with h | h
  · cases h with
    | start => simp [spokeCut,hub] at ha
    | radial j q r h =>
      have ho : i = j ∧ threshold.val ≤ q.val := by simpa [spokeCut,spoke] using ha
      have hf : ¬(i = j ∧ threshold.val ≤ r.val) := by
        intro hf
        simp [spokeCut,spoke,hf] at hb
      exact (hf ⟨ho.1,by omega⟩).elim
    | rim j l q hq h => exact (ne_of_lt (wheel_rim_not_tight i hq h).2 ht).elim
  · cases h with
    | start j q h =>
      have ho : i = j ∧ threshold.val ≤ q.val := by simpa [spokeCut,spoke] using ha
      have he : threshold = q := Fin.ext (by omega)
      subst q
      have heJ := ho.1
      subst j
      simp [spokeEdge,h]
    | radial j q r h =>
      have ho : i = j ∧ threshold.val ≤ r.val := by simpa [spokeCut,spoke] using ha
      have hf : ¬(i = j ∧ threshold.val ≤ q.val) := by
        intro hf
        simp [spokeCut,spoke,hf] at hb
      have hq : q.val < threshold.val := by omega
      have he : threshold = r := Fin.ext (by omega)
      subst r
      have heJ := ho.1
      subst j
      have h0 : threshold.val ≠ 0 := by omega
      have H : (⟨threshold.val-1,by omega⟩ : Fin d) = q := Fin.ext (by change threshold.val - 1 = q.val; omega)
      simp [spokeEdge,h0,H]
    | rim j l q hq h =>
      have H := (wheel_rim_not_tight i hq h).1
      linarith

#print axioms wheel_adj_potential
#print axioms spokeEdge_tight_cut
end KiwiLean.Wave5_7
