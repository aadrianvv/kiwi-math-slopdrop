import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The exact polynomial frame used in the packed Fourier certificate. -/
namespace KiwiLean.S0002.StereographicFrame
noncomputable section
abbrev Vec := Fin 3 → ℝ

def dot (a b : Vec) : ℝ := a 0*b 0+a 1*b 1+a 2*b 2
def D (p q : ℝ) : ℝ := 1+p^2+q^2
def N (p q : ℝ) : Vec := ![2*p, 2*q, 1-p^2-q^2]
def E (p q : ℝ) : Vec := ![1-p^2+q^2, -2*p*q, -2*p]
def G (p q : ℝ) : Vec := ![-2*p*q, 1+p^2-q^2, -2*q]

def divide (v : Vec) (d : ℝ) : Vec := fun i => v i/d

theorem D_pos (p q : ℝ) : 0 < D p q := by unfold D; nlinarith [sq_nonneg p, sq_nonneg q]

theorem polynomial_frame (p q : ℝ) :
    dot (N p q) (N p q) = D p q ^ 2 ∧
    dot (E p q) (E p q) = D p q ^ 2 ∧
    dot (G p q) (G p q) = D p q ^ 2 ∧
    dot (N p q) (E p q)=0 ∧ dot (N p q) (G p q)=0 ∧ dot (E p q) (G p q)=0 := by
  simp [dot,N,E,G,D] ; ring_nf ; simp

theorem dot_divide (a b : Vec) (d : ℝ) :
    dot (divide a d) (divide b d) = dot a b/d^2 := by
  simp only [dot,divide,div_eq_mul_inv,← inv_pow]
  ring

theorem normalized_frame (p q : ℝ) :
    let n := divide (N p q) (D p q)
    let e := divide (E p q) (D p q)
    let g := divide (G p q) (D p q)
    dot n n=1 ∧ dot e e=1 ∧ dot g g=1 ∧ dot n e=0 ∧ dot n g=0 ∧ dot e g=0 := by
  dsimp
  obtain ⟨hn,he,hg,hne,hng,heg⟩ := polynomial_frame p q
  simp [dot_divide,hn,he,hg,hne,hng,heg,(D_pos p q).ne']

/-- Every sphere normal except the south pole is obtained from the rational
chart, so no numerical mesh or approximate coverage is needed. -/
theorem chart_surjective (n : Vec) (hn : dot n n=1) (hs : n 2 ≠ -1) :
    divide (N (n 0/(1+n 2)) (n 1/(1+n 2)))
      (D (n 0/(1+n 2)) (n 1/(1+n 2))) = n := by
  have hz : 1+n 2 ≠ 0 := by intro h; apply hs; linarith
  have hn' : n 0^2+n 1^2+n 2^2=1 := by unfold dot at hn; nlinarith [hn]
  have hd : D (n 0/(1+n 2)) (n 1/(1+n 2)) = 2/(1+n 2) := by
    unfold D
    field_simp [hz]
    nlinarith [hn']
  ext i
  fin_cases i <;> simp [divide,N,hd] <;> field_simp [hz]; nlinarith [hn']

end
end KiwiLean.S0002.StereographicFrame
