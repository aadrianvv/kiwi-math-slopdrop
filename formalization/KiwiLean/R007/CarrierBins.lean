import KiwiLean.R007.CompactCarrier
import KiwiLean.R007.BufferedSplice

/-! # Pairing central carriers by side and terminal charge -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT BlockFourier

private theorem matching_pairs {m n r : ℕ} (hm : 0 < m) (hr : m+r=n)
    {A : ℝ} {K : Type} [Fintype K] (key : carrier m A → K)
    (match_key : ∀ a b, key a = key b → matched m.sqrt r (a.val,b.val)) :
    Fintype.card (carrier m A)^2 ≤ Fintype.card K * Nat.card (Ordered n) := by
  classical
  let B (i : K) := {u : carrier m A // key u = i}
  let pairs := Σ i : K, B i × B i
  let f (z : pairs) : Match m m.sqrt r :=
    ⟨_, match_key z.2.1.val z.2.2.val (z.2.1.property.trans z.2.2.property.symm)⟩
  have inj : Function.Injective f := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
    have ha : a.val = c.val := Subtype.ext (congrArg (fun z : Match m m.sqrt r => z.val.1) he)
    have hb : b.val = d.val := Subtype.ext (congrArg (fun z : Match m m.sqrt r => z.val.2) he)
    have e : i = j := a.property.symm.trans ((congrArg key ha).trans c.property)
    subst j
    rw [show a=c from Subtype.ext ha,show b=d from Subtype.ext hb]
  let g (i : K) := Nat.card (B i)
  have he : Fintype.card (carrier m A) = ∑ i, g i := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_congr (Equiv.sigmaFiberEquiv key),Nat.card_sigma]
  have hu : (∑ i, g i ^ 2) ≤ Nat.card (Ordered n) := by
    have he := (Nat.card_le_card_of_injective f inj).trans (matched_count hm hr m.sqrt)
    simpa only [pairs,Nat.card_sigma,Nat.card_prod,pow_two,g] using he
  rw [he]
  have hb : (∑ i, g i)^2 ≤ Fintype.card K * (∑ i, g i^2) := by
    simpa only [card_univ,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=g)
  exact hb.trans (Nat.mul_le_mul_left _ hu)

private theorem side_slot {m : ℕ} {A : ℝ} (u : carrier m A) :
    let M := temperature m
    let x := M*b-sqrt M
    ⌊x⌋₊ ≤ u.val.val.d ∧ u.val.val.d - ⌊x⌋₊ < ⌈2*sqrt M⌉₊+2 := by
  let M := temperature m
  let d := u.val.val.d
  let x := M*b-sqrt M
  have hp : 0 < sqrt M := sqrt_pos.mpr (temperature_pos _)
  have he : |((d:ℝ)-M*b)/sqrt M| ≤ 1 := u.property.1
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have h1 := (le_div_iff₀ hp).mp hl
  have h2 := (div_le_iff₀ hp).mp hu
  have hx : x ≤ (d:ℝ) := by unfold x; linarith
  have ha := Nat.floor_mono hx
  rw [Nat.floor_natCast] at ha
  have h3 := Nat.lt_floor_add_one x
  have h4 := Nat.le_ceil (2*sqrt M)
  have hb : (d:ℝ) < (⌊x⌋₊:ℝ)+(⌈2*sqrt M⌉₊:ℝ)+2 := by unfold x at *; linarith
  have hc : d < ⌊x⌋₊ + ⌈2*sqrt M⌉₊ + 2 := by exact_mod_cast hb
  exact ⟨ha,show d - ⌊x⌋₊ < ⌈2*sqrt M⌉₊ + 2 by omega⟩

private theorem charge_slot {m : ℕ} (hm : 0 < m) {A : ℝ} (u : carrier m A) :
    charge u.val / m.sqrt < ⌈A / (m.sqrt:ℝ)⌉₊+1 := by
  have hp := Nat.sqrt_pos.mpr hm
  have hp' : 0 < (m.sqrt:ℝ) := by exact_mod_cast hp
  have hh : (charge u.val:ℝ) ≤ A := u.property.2.2
  have hc := (div_le_iff₀ hp').mp (Nat.le_ceil (A / m.sqrt))
  have hs : charge u.val ≤ ⌈A / (m.sqrt:ℝ)⌉₊ * m.sqrt := by exact_mod_cast hh.trans hc
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul]
  omega

private theorem mass_near {m r : ℕ} {A : ℝ} (hm : 0 < m) (hr : 2*m.sqrt ≤ r)
    (u v : carrier m A) (he : u.val.val.d = v.val.val.d)
    (h : charge u.val/m.sqrt = charge v.val/m.sqrt) :
    m.sqrt + arrayMass v.val.val.counts.1 ≤ r + arrayMass u.val.val.counts.1 := by
  have hp := Nat.sqrt_pos.mpr hm
  have hc := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (charge u.val/m.sqrt))
  rw [Nat.succ_mul,h] at hc
  have hh := Nat.div_mul_le_self (charge v.val) m.sqrt
  have ha := charge_eq u.val u.property.2.1
  have hb := charge_eq v.val v.property.2.1
  have hu : u.val.val.d^2 + arrayMass u.val.val.counts.1 + arrayMass u.val.val.counts.2 = m :=
    u.val.property
  have hv : v.val.val.d^2 + arrayMass v.val.val.counts.1 + arrayMass v.val.val.counts.2 = m :=
    v.val.property
  have hsq := congrArg (fun n : ℕ => n^2) he
  omega

theorem carrier_pairs {m n r : ℕ} (hm : 0 < m) (hr : m+r=n) (hl : 2*m.sqrt ≤ r)
    (A : ℝ) :
    Fintype.card (carrier m A)^2 ≤
      ((⌈2*sqrt (temperature m)⌉₊+2)*(⌈A / (m.sqrt:ℝ)⌉₊+1))*Nat.card (Ordered n) := by
  let x := temperature m*b-sqrt (temperature m)
  let K := Fin (⌈2*sqrt (temperature m)⌉₊+2) × Fin (⌈A / (m.sqrt:ℝ)⌉₊+1)
  let key (u : carrier m A) : K :=
    (⟨u.val.val.d-⌊x⌋₊,(side_slot u).2⟩,⟨charge u.val/m.sqrt,charge_slot hm u⟩)
  have hk : Fintype.card K = _ := Fintype.card_prod _ _
  rw [Fintype.card_fin,Fintype.card_fin] at hk
  rw [← hk]
  apply matching_pairs hm hr key
  intro u v he
  have hs : u.val.val.d-⌊x⌋₊ = v.val.val.d-⌊x⌋₊ := congrArg (fun k : K => k.1.val) he
  have hc : charge u.val/m.sqrt = charge v.val/m.sqrt := congrArg (fun k : K => k.2.val) he
  have h1 : ⌊x⌋₊ ≤ u.val.val.d := (side_slot u).1
  have h2 : ⌊x⌋₊ ≤ v.val.val.d := (side_slot v).1
  have hd : u.val.val.d = v.val.val.d := by omega
  exact ⟨hd,u.property.2.1,v.property.2.1,mass_near hm hl u v hd hc,mass_near hm hl v u hd.symm hc.symm⟩

#print axioms carrier_pairs
end KiwiLean.R007.Switch
