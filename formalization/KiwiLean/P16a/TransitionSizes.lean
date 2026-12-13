module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Rounding the prime counts of both blocks in a transition rectangle. -/

@[expose] public section
namespace KiwiLean.P16a

/-- The ceiling of the first block count consumes at most one unit per
column. This fits inside the margin from the strict profile estimate. -/
theorem transition_sizes {D K ε : ℝ} {s : ℕ} (hD : 0 < D) (_hD' : D < 4)
    (hK : 4 < K) (he : 0 < ε) (_he' : ε < 1/10) (hk : 4*(1+2*ε) < K)
    (hp : ∀ x : ℝ, 0 ≤ x → x ≤ 1+ε → D*x*(1-x+4*ε)+x/K ≤ 1-4*ε)
    (hs : 1 ≤ s) (hes : 1 ≤ ε*s) :
    ∃ H : ℝ, ∀ U L h : ℝ, 0 < U → 0 < L → H ≤ h → h*U ≤ D*(L-2*U) →
      let R := ⌈K*h⌉₊
      R/2+1+2*⌊(1+ε)*h⌋₊ ≤ R ∧
      ∀ r : ℕ, (r:ℝ) ≤ (1+ε)*h →
        let z := 1-(r:ℝ)/h+4*ε
        ∃ a b : ℕ, a+b ≤ 1000*s ∧ (r:ℝ)*(s*z*U) ≤ a*(L-2*U) ∧
          (r:ℝ)*(z*U) ≤ b*(L/10) ∧ r+a*(R/s+1)+b*s ≤ R := by
  refine ⟨201*s/ε,?_⟩
  intro U L h hU hL hh hhu R
  have hs₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : 0 < (s:ℝ) := by linarith
  have hK₀ : 0 < K := by linarith
  have hh₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hR : K*h ≤ R := Nat.le_ceil _
  have hlarge : 201*(s:ℝ) ≤ ε*h := by rw [mul_comm ε]; exact (div_le_iff₀ he).mp hh
  have hR' : h ≤ R := (le_mul_of_one_le_left hh₀.le (by linarith : 1 ≤ K)).trans hR
  constructor
  · have hb : (2:ℝ) + 4*(⌊(1+ε)*h⌋₊:ℝ) ≤ R := by
      linarith only [Nat.floor_le (by positivity : 0 ≤ (1+ε)*h),hR,
        mul_lt_mul_of_pos_right hk hh₀,hlarge,hs₁]
    have : 2 + 4*⌊(1+ε)*h⌋₊ ≤ R := by exact_mod_cast hb
    omega
  intro r hr z
  let x := (r:ℝ)/h
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1+ε := (div_le_iff₀ hh₀).mpr hr
  have hxz : z = 1-x+4*ε := rfl
  have hz : 0 < z := by linarith only [hxz,hx',he]
  have hprof : D*x*z + x/K ≤ 1-4*ε := hp x hx hx'
  have hd : D*x*z ≤ 1 := by linarith only [hprof,he,div_nonneg hx hK₀.le]
  have hl : 0 < L-2*U := pos_of_mul_pos_right ((mul_pos hh₀ hU).trans_le hhu) hD.le
  have hblock : (r:ℝ)*(z*U) ≤ D*x*z*(L-2*U) := by
    have hrx : x*h = r := div_mul_cancel₀ _ hh₀.ne'
    linarith only [mul_le_mul_of_nonneg_left hhu (mul_nonneg hx hz.le),
      congrArg (fun y : ℝ => y*(z*U)) hrx]
  let a := ⌈s*(D*x*z)⌉₊
  have ha : s*(D*x*z) ≤ a := Nat.le_ceil _
  have ha' : (a:ℝ) < s*(D*x*z)+1 := Nat.ceil_lt_add_one (by positivity)
  have han : a ≤ s := Nat.ceil_le.mpr (mul_le_of_le_one_right hs₀.le hd)
  refine ⟨a,200,by omega,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ha hl.le,
      mul_le_mul_of_nonneg_left hblock hs₀.le]
  · push_cast
    linarith only [hblock,mul_le_mul_of_nonneg_right hd hl.le,hL,hU]
  have hratio : (a:ℝ) + s*(x/K) ≤ s*(1-3*ε) := by
    linarith only [ha',hes,mul_le_mul_of_nonneg_left hprof hs₀.le]
  have hrR : (r:ℝ) ≤ x/K*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (div_nonneg hx hK₀.le))
    unfold x
    field_simp
    exact le_rfl
  have hdv : ((R/s:ℕ):ℝ)*s ≤ R := by exact_mod_cast Nat.div_mul_le_self R s
  have hc : (a:ℝ)*((R/s:ℕ):ℝ) + r ≤ (1-3*ε)*R := by
    apply le_of_mul_le_mul_right _ hs₀
    linarith only [mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left hdv (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right hrR hs₀.le]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [hc,hlarge,mul_le_mul_of_nonneg_left hR' he.le,
    Nat.cast_le (α := ℝ) |>.mpr han,mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) R)]

end KiwiLean.P16a
