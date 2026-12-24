import KiwiLean.S0002.DensePolyInteger
import KiwiLean.S0002.DensePolyBounds
import KiwiLean.S0002.HomogeneousBridge

/-! Packed checking of the 61-term homogeneous numerator using scalar
arithmetic, with proved digit bounds. Concrete table witnesses are separate
files so each kernel computation is independently replayable. -/
namespace KiwiLean.S0002.HomogeneousPacked
open DensePolyCertificate DensePolyInteger DensePolyBounds HomogeneousInput HomogeneousBridge

def massEstimate (R T : ℕ) : List Term → ℕ
  | [] => (denominator/6 : ℤ).natAbs*4^24
  | (i,j,a)::ts => a.natAbs*(R^i*T^j*4^(24-2*i-3*j))+massEstimate R T ts

def widthEstimate (R T : ℕ) : List Term → ℕ
  | [] => 49
  | (i,j,_)::ts => max (3+i*R+j*T+2*(24-2*i-3*j)) (widthEstimate R T ts)

lemma mass_accumulate_le (R T : Poly) (ts : List Term) :
    mass (accumulate R T ts)≤massEstimate (mass R) (mass T) ts := by
  have hL : mass L=4 := by decide
  induction ts with
  | nil =>
    simp only [accumulate,massEstimate,mass_scale,Int.natAbs_neg]
    rw [← hL]
    exact Nat.mul_le_mul_left _ (mass_pow L 24)
  | cons p ts ih =>
    obtain ⟨i,j,a⟩ := p
    have H := mass_add (scalePoly a (mulPoly (mulPoly (powPoly R i) (powPoly T j)) (powPoly L (24-2*i-3*j)))) (accumulate R T ts)
    have hp := (mass_mul (powPoly R i) (powPoly T j)).trans (Nat.mul_le_mul (mass_pow R i) (mass_pow T j))
    have hp' := (mass_mul (mulPoly (powPoly R i) (powPoly T j)) (powPoly L (24-2*i-3*j))).trans
      (Nat.mul_le_mul hp (mass_pow L (24-2*i-3*j)))
    rw [hL] at hp'
    simp only [accumulate,massEstimate,mass_scale]
    rw [mass_scale] at H
    exact H.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hp') ih)

lemma width_accumulate_le (R T : Poly) (ts : List Term) :
    width (accumulate R T ts)≤widthEstimate (width R) (width T) ts := by
  have hL : width L=2 := by decide
  induction ts with
  | nil =>
    simp only [accumulate,widthEstimate,width_scale]
    have H := width_pow L 24
    rw [hL] at H
    exact H
  | cons p ts ih =>
    obtain ⟨i,j,a⟩ := p
    have H := width_add (scalePoly a (mulPoly (mulPoly (powPoly R i) (powPoly T j)) (powPoly L (24-2*i-3*j)))) (accumulate R T ts)
    have hp := width_mul (powPoly R i) (powPoly T j)
    have hr := width_pow R i
    have ht := width_pow T j
    have hl := width_pow L (24-2*i-3*j)
    rw [hL] at hl
    have hp' := width_mul (mulPoly (powPoly R i) (powPoly T j)) (powPoly L (24-2*i-3*j))
    rw [width_scale] at H
    simp only [accumulate,widthEstimate,width_scale]
    omega

/-- Integer evaluator for the exact sum, with no dense convolution. -/
def integerSum (l r t : ℤ) : List Term → ℤ
  | [] => -(denominator/6)*l^24
  | (i,j,a)::ts => a*(r^i*t^j*l^(24-2*i-3*j))+integerSum l r t ts

lemma eval_accumulate_int (x y : ℤ) (R T : Poly) (ts : List Term) :
    DensePolyInteger.eval x y (accumulate R T ts)=
      integerSum (DensePolyInteger.eval x y L) (DensePolyInteger.eval x y R)
        (DensePolyInteger.eval x y T) ts := by
  induction ts with
  | nil => simp [accumulate,integerSum]
  | cons p ts ih => obtain ⟨i,j,a⟩ := p; simp [accumulate,integerSum,ih]

/-- Generic packed proof certificate: the reviewed scalar equality and two
small numeric bounds prove exact real evaluation equality with a literal table. -/
theorem packed_accumulate_real {B K : ℕ} (hB : 1<B) (R T table : Poly)
    (hwidth : max (widthEstimate (width R) (width T) terms) (width table)≤K)
    (hmass : massEstimate (mass R) (mass T) terms+mass table<B)
    (heq : integerSum (DensePolyInteger.eval (B^K:ℕ) B L) (DensePolyInteger.eval (B^K:ℕ) B R)
      (DensePolyInteger.eval (B^K:ℕ) B T) terms = DensePolyInteger.eval (B^K:ℕ) B table) :
    ∀ x y : ℝ, evalPoly x y (accumulate R T terms) = evalPoly x y table := by
  apply packed_eq_real hB (accumulate R T terms) table
  · intro row hr
    have H := row_width_bound _ _ hr
    have H' := width_add (accumulate R T terms) (scalePoly (-1) table)
    rw [width_scale] at H'
    have H'' := width_accumulate_le R T terms
    omega
  · intro row hr z hz
    have H := digit_bound _ _ hr _ hz
    have H' := mass_add (accumulate R T terms) (scalePoly (-1) table)
    rw [mass_scale] at H'
    norm_num at H'
    have H'' := mass_accumulate_le R T terms
    omega
  · rw [eval_accumulate_int,heq]

end KiwiLean.S0002.HomogeneousPacked
