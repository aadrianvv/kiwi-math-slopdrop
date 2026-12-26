import KiwiLean.R404.Dec26EightCorners
/-! An actual half-offset grid transverse to *all* four sides, at
every common integer dilation, not merely a genericity assumption or
a choice depending on the sampled configuration. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def halfGrid (m:ℕ)(j:Site):Site:=((2*j.1+1)*(m:ℤ),(2*j.2+1)*(m:ℤ))
def aligned (D:Rect)(m:ℕ):Prop :=
  (∃i:ℤ,D.xlo=2*i*m)∧(∃i:ℤ,D.xhi=2*i*m)∧
  (∃i:ℤ,D.ylo=2*i*m)∧(∃i:ℤ,D.yhi=2*i*m)
theorem odd_away (m H:ℕ)(gap:H<m)(i j:ℤ):
    clearLine ((2*i+1)*(m:ℤ)) (2*j*(m:ℤ)) H:=by
  have sm:(H:ℤ)<m:=by exact_mod_cast gap
  have mp:0≤(m:ℤ):=by positivity
  by_cases lt:i<j
  · left
    have le:2*i+1≤2*j-1:=by omega
    linarith only [mul_le_mul_of_nonneg_right le mp,sm]
  right
  have le:2*j+1≤2*i+1:=by omega
  linarith only [mul_le_mul_of_nonneg_right le mp,sm]

theorem half_grid_transverse (D:Rect)(m H:ℕ)(gap:H<m)(base:aligned D m)(j:Site):
    Transverse D (halfGrid m j) (2*m) H:=by
  obtain ⟨⟨a,la⟩,⟨b,lb⟩,⟨c,lc⟩,⟨e,le⟩⟩:=base
  have each (z t:ℤ)(s:Bool):
      clearLine (rail ((2*z+1)*(m:ℤ)-2*(2*m:ℕ)) ((2*z+1)*(m:ℤ)+2*(2*m:ℕ)) s) (2*t*m) H:=by
    cases s
    · convert odd_away m H gap (z+2) t using 1; simp only [rail,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]; ring
    convert odd_away m H gap (z-2) t using 1; simp only [rail,ite_true,Nat.cast_mul,Nat.cast_ofNat]; ring
  constructor
  · intro s
    rw [la,lb]
    exact ⟨each j.1 a s,each j.1 b s⟩
  intro s
  rw [lc,le]
  exact ⟨each j.2 c s,each j.2 e s⟩

#print axioms half_grid_transverse
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

