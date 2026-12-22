import KiwiLean.S0007.IntegerOptimum

/-!
A quantitative, purely algebraic concentration argument for the rational
barbell objective.  In combination with the finite parameter-improvement
comparisons, this removes the asymptotic balance premise within the class of
barbells. It does not by itself identify effective resistances or establish
that arbitrary extremizing connected graphs are barbells.
-/
namespace KiwiLean.S0007

theorem mass_le_square {a : ℝ} (ha : 1 ≤ a) : mass a ≤ a^2 := by
  unfold mass
  linarith

theorem fromTerminal_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ fromTerminal a := by
  unfold fromTerminal
  positivity

theorem fromTerminal_le {a : ℝ} (ha : 1 ≤ a) : fromTerminal a ≤ 2*a := by
  unfold fromTerminal
  apply (div_le_iff₀ (by linarith : 0 < a)).2
  nlinarith

theorem inside_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ inside a := by
  unfold inside
  apply div_nonneg _ (by linarith)
  have he : mass a ^ 2 - a^2 - (a-1)^3 = (a-1)^2*(mass a+1) := by
    unfold mass
    ring
  rw [he]
  have hm := mass_pos a
  positivity

theorem inside_le {a : ℝ} (ha : 1 ≤ a) : inside a ≤ a*mass a := by
  unfold inside
  apply (div_le_iff₀ (by linarith : 0 < a)).2
  have hm := mass_pos a
  have hp := mul_le_mul_of_nonneg_left (mass_le_square ha) (le_of_lt hm)
  have hk : 0 ≤ (a-1)^3 := by positivity
  nlinarith [sq_nonneg a]

private theorem harmonic_mono {u v U V : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huU : u ≤ U) (hvV : v ≤ V) :
    u*v/(u+v) ≤ U*V/(U+V) := by
  have hU : 0 < U := lt_of_lt_of_le hu huU
  have hV : 0 < V := lt_of_lt_of_le hv hvV
  calc
    u*v/(u+v) ≤ U*v/(U+v) := by
      apply (div_le_div_iff₀ (by linarith : 0 < u+v) (by linarith : 0 < U+v)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr huU) (sq_nonneg v)]
    _ ≤ U*V/(U+V) := by
      apply (div_le_div_iff₀ (by linarith : 0 < U+v) (by linarith : 0 < U+V)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hvV) (sq_nonneg U)]

private theorem mass_harmonic_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mass a * mass b/(mass a+mass b) ≤ a*b/2 := by
  have h₀ := harmonic_mono (mass_pos a) (mass_pos b) (mass_le_square ha) (mass_le_square hb)
  refine h₀.trans ?_
  apply (div_le_iff₀ (by positivity : 0 < a^2+b^2)).2
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ b)) (sq_nonneg (a-b))]

/-- A uniform upper estimate including the non-leading terms of (1). -/
theorem objective_upper {a b I : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hI : 0 ≤ I) :
    objective a b I ≤ I*a*b/2 + 5*(a+b+I)^2 := by
  let A := mass a
  let B := mass b
  let U := fromTerminal a
  let V := fromTerminal b
  let C := inside a
  let E := inside b
  let M := A+B+2*I
  let n := a+b+I
  have hA : 0 < A := mass_pos a
  have hB : 0 < B := mass_pos b
  have hU : 0 ≤ U := fromTerminal_nonneg ha
  have hV : 0 ≤ V := fromTerminal_nonneg hb
  have hU' : U ≤ 2*a := fromTerminal_le ha
  have hV' : V ≤ 2*b := fromTerminal_le hb
  have hC : C ≤ a*A := inside_le ha
  have hE : E ≤ b*B := inside_le hb
  have hM : 0 < M := by dsimp [M]; linarith
  have hAM : A ≤ M := by dsimp [M]; linarith
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hIM : 2*I ≤ M := by dsimp [M]; linarith
  have hABM : A+B ≤ M := by dsimp [M]; linarith
  have hcross : A*B ≤ (a*b/2)*M := by
    have hh := (div_le_iff₀ (by linarith : 0 < A+B)).1 (mass_harmonic_le ha hb)
    exact hh.trans (mul_le_mul_of_nonneg_left hABM (by positivity))
  have p1 := mul_le_mul_of_nonneg_left hcross (by linarith : 0 ≤ I+1)
  have p2 : U*B ≤ (2*a)*M := calc
    U*B ≤ U*M := mul_le_mul_of_nonneg_left hBM hU
    _ ≤ (2*a)*M := mul_le_mul_of_nonneg_right hU' (le_of_lt hM)
  have p3 : V*A ≤ (2*b)*M := calc
    V*A ≤ V*M := mul_le_mul_of_nonneg_left hAM hV
    _ ≤ (2*b)*M := mul_le_mul_of_nonneg_right hV' (le_of_lt hM)
  have p4 : C ≤ a*M := hC.trans (mul_le_mul_of_nonneg_left hAM (by linarith))
  have p5 : E ≤ b*M := hE.trans (mul_le_mul_of_nonneg_left hBM (by linarith))
  have p6 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hABM hI) (by linarith : 0 ≤ I+1)
  have p7 : 2*I*(U+V) ≤ (2*a+2*b)*M := calc
    2*I*(U+V) ≤ M*(U+V) := mul_le_mul_of_nonneg_right hIM (by linarith)
    _ ≤ M*(2*a+2*b) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM)
    _ = _ := by ring
  have p8 : (2/3:ℝ)*I*(I+1)*(I-1) ≤ (I^2/3)*M := by
    have hp := mul_le_mul_of_nonneg_left hIM (by positivity : 0 ≤ I^2/3)
    linarith only [hp, hI, show (2/3:ℝ)*I*(I+1)*(I-1) = (I^2/3)*(2*I)-(2/3)*I by ring]
  have hest :
      resistanceNumerator a b I ≤
        (I*a*b/2 + (a*b/2 + 5*(a+b) + I*(I+1) + I^2/3))*M := by
    change (I+1)*A*B + U*B + V*A + C + E +
      (A+B)*I*(I+1) + 2*I*(U+V) + (2/3)*I*(I+1)*(I-1) ≤ _
    linarith only [p1,p2,p3,p4,p5,p6,p7,p8,
      show (I+1)*A*B = (I+1)*(A*B) by ring]
  have hn : 2 ≤ n := by dsimp [n]; linarith
  have han : a ≤ n := by dsimp [n]; linarith
  have hbn : b ≤ n := by dsimp [n]; linarith
  have hIn : I ≤ n := by dsimp [n]; linarith
  have hsum : a+b ≤ n := by dsimp [n]; linarith
  have q1 : a*b ≤ n*n := calc
    a*b ≤ n*b := mul_le_mul_of_nonneg_right han (by linarith)
    _ ≤ n*n := mul_le_mul_of_nonneg_left hbn (by linarith)
  have q2 : I^2 ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hIn) (show 0 ≤ I+n by linarith)]
  have q3 : 2*n ≤ n^2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n by linarith)]
  have herror : a*b/2 + 5*(a+b) + I*(I+1) + I^2/3 ≤ 5*n^2 := by
    nlinarith only [q1,q2,q3,hsum,hIn]
  change resistanceNumerator a b I / M ≤ _
  apply (div_le_iff₀ hM).2
  exact hest.trans (mul_le_mul_of_nonneg_right (by dsimp [n] at *; linarith [herror]) (le_of_lt hM))

/-- The gap in the leading term splits into the sum imbalance and difference imbalance. -/
theorem leading_gap (a b I : ℝ) :
    (a+b+I)^3/54 - I*a*b/2 =
      (a+b - 2*(a+b+I)/3)^2*(a+b+(a+b+I)/3)/8 + I*(a-b)^2/8 := by
  ring

/-- A matching lower estimate for balanced clique parameters. -/
theorem balanced_lower {k I : ℝ} (hk : 1 ≤ k) (hI : 1 ≤ I) :
    I/2*(mass k-I) ≤ objective k k I := by
  let A := mass k
  let U := fromTerminal k
  let C := inside k
  have hA : 0 < A := mass_pos k
  have hU : 0 ≤ U := fromTerminal_nonneg hk
  have hC : 0 ≤ C := inside_nonneg hk
  have hM : 0 < A+A+2*I := by positivity
  have hmain : (I/2*(A-I))*(A+A+2*I) ≤ (I+1)*A*A := by
    have p1 : 0 ≤ I*I^2 := by positivity
    have p2 : 0 ≤ A^2 := sq_nonneg A
    nlinarith only [p1,p2]
  have h₁ : 0 ≤ U*A := by positivity
  have h₂ : 0 ≤ (A+A)*I*(I+1) := by positivity
  have h₃ : 0 ≤ 2*I*(U+U) := by positivity
  have hI' : 0 ≤ I-1 := by linarith
  have h₄ : 0 ≤ (2/3:ℝ)*I*(I+1)*(I-1) := by positivity
  change _ ≤ resistanceNumerator k k I / (A+A+2*I)
  apply (le_div_iff₀ hM).2
  change _ ≤ (I+1)*A*A + U*A + U*A + C + C +
       (A+A)*I*(I+1) + 2*I*(U+U) + (2/3)*I*(I+1)*(I-1)
  linarith only [hmain,h₁,h₂,h₃,h₄,hC]


theorem balanced_lower_estimate {k I : ℝ} (hk : 1 ≤ k)
    (hI : k ≤ I) (hI2 : I ≤ k+2) :
    (k+k+I)^3/54 - (k+k+I)^2 ≤ objective k k I := by
  let n := k+k+I
  have hn : 2 ≤ n := by dsimp [n]; linarith
  have hIn : I ≤ n := by dsimp [n]; linarith
  have hsum : k+I-1 ≤ n := by dsimp [n]; linarith
  have hsq : (I-k)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2-(I-k) by linarith) (show 0 ≤ 2+(I-k) by linarith)]
  have hsz : I+8*k ≤ 4*n := by dsimp [n]; linarith
  have hgap : (I-k)^2*(I+8*k) ≤ 16*n := calc
    (I-k)^2*(I+8*k) ≤ 4*(I+8*k) := mul_le_mul_of_nonneg_right hsq (by linarith)
    _ ≤ 16*n := by linarith
  have hgapId : n^3/54 - I*k*k/2 = (I-k)^2*(I+8*k)/54 := by dsimp [n]; ring
  have herr : I*(k+I-1) ≤ n*n := calc
    I*(k+I-1) ≤ n*(k+I-1) := mul_le_mul_of_nonneg_right hIn (by linarith)
    _ ≤ n*n := mul_le_mul_of_nonneg_left hsum (by linarith)
  have hn2 : 2*n ≤ n^2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n by linarith)]
  have hmain := balanced_lower hk (by linarith : 1 ≤ I)
  change n^3/54 - n^2 ≤ objective k k I
  unfold mass at hmain
  nlinarith only [hgap,hgapId,herr,hn,hn2,hmain]

/-- A maximizing triple is in the finite-comparison region once the count is
sufficiently large; all estimates are explicit. -/
theorem concentrate {a b I : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hI : 0 ≤ I)
    (hn : (1000000:ℝ) ≤ a+b+I)
    (hlower : (a+b+I)^3/54-(a+b+I)^2 ≤ objective a b I) :
    4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ I ∧ I+2 ≤ 2*a ∧ I+2 ≤ 2*b := by
  let n := a+b+I
  let S := a+b
  let d := S-2*n/3
  let e := a-b
  change 1000000 ≤ n at hn
  change n^3/54-n^2 ≤ objective a b I at hlower
  have hn0 : 0 < n := by linarith
  have hupper := objective_upper ha hb hI
  change objective a b I ≤ I*a*b/2+5*n^2 at hupper
  have hgap := leading_gap a b I
  change n^3/54 - I*a*b/2 = d^2*(S+n/3)/8 + I*e^2/8 at hgap
  have hsum : d^2*(S+n/3)/8+I*e^2/8 ≤ 6*n^2 := by linarith only [hgap,hupper,hlower]
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hnon1 : 0 ≤ d^2*(S+n/3)/8 := by positivity
  have hnon2 : 0 ≤ I*e^2/8 := by positivity
  have hprod := mul_le_mul_of_nonneg_left (show n/3 ≤ S+n/3 by linarith) (sq_nonneg d)
  have hdsqmul : d^2*n ≤ (144*n)*n := by nlinarith only [hprod,hsum,hnon2]
  have hdsq : d^2 ≤ 144*n := le_of_mul_le_mul_right hdsqmul hn0
  have hdsq' : d^2 ≤ (n/24)^2 := hdsq.trans (by
    nlinarith [mul_nonneg (show 0 ≤ n-82944 by linarith) (le_of_lt hn0)])
  have hda := sq_le_sq.mp hdsq'
  rw [abs_of_nonneg (show 0 ≤ n/24 by linarith)] at hda
  have hd := abs_le.mp hda
  have hI4 : n/4 ≤ I := by dsimp [d,S,n] at *; linarith [hd.1,hd.2]
  have heprod := mul_le_mul_of_nonneg_right hI4 (sq_nonneg e)
  have hesqmul : e^2*n ≤ (192*n)*n := by nlinarith only [heprod,hsum,hnon1]
  have hesq : e^2 ≤ 192*n := le_of_mul_le_mul_right hesqmul hn0
  have hesq' : e^2 ≤ (n/24)^2 := hesq.trans (by
    nlinarith [mul_nonneg (show 0 ≤ n-110592 by linarith) (le_of_lt hn0)])
  have hea := sq_le_sq.mp hesq'
  rw [abs_of_nonneg (show 0 ≤ n/24 by linarith)] at hea
  have he := abs_le.mp hea
  dsimp [d,e,S,n] at hd he hn hI4
  rcases hd with ⟨hd1,hd2⟩
  rcases he with ⟨he1,he2⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact optimum within the rational barbell objective for every order at
least one million.  No balance or asymptotic premise is needed. -/
theorem maximizing_parameters_eventual (a b I : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hn : 1000000 ≤ a+b+I)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  let n := a+b+I
  let k := n/3
  let J := n-2*k
  have hk : 1 ≤ k := by dsimp [k,n]; omega
  have hJ : k ≤ J := by dsimp [J,k]; omega
  have hJ2 : J ≤ k+2 := by dsimp [J,k]; omega
  have heq : k+k+J = a+b+I := by dsimp [J,k,n]; omega
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hJR : (k:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ2R : (J:ℝ) ≤ k+2 := by exact_mod_cast hJ2
  have heqR : (k:ℝ)+k+J = (a:ℝ)+b+I := by exact_mod_cast heq
  have he := balanced_lower_estimate hkR hJR hJ2R
  rw [heqR] at he
  have hlow := he.trans (hmax k k J (by omega) (by omega) heq)
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hIR : (0:ℝ) ≤ I := by positivity
  have hnR : (1000000:ℝ) ≤ (a:ℝ)+b+I := by exact_mod_cast hn
  obtain ⟨ha',hb',hI',hna,hnb⟩ := concentrate haR hbR hIR hnR hlow
  exact maximizing_parameters a b I (by exact_mod_cast ha') (by exact_mod_cast hb')
    (by exact_mod_cast hI') (by exact_mod_cast hna) (by exact_mod_cast hnb) hmax

#print axioms maximizing_parameters_eventual

end KiwiLean.S0007
