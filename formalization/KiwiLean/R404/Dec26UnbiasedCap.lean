import KiwiLean.R404.Dec26ScaleWeightedProgram
import KiwiLean.R404.Dec26EightCorners
/-! Exact magnification for the one-site-extended ordinary gate safety
test. Use splice radius nH (so the ordinary four-arm input uses h=nH−1);
cap nH+1 is inside nD iff the UNscaled cap of radius H has strictly
interior margins on all sides. This includes equalities and corners. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def strictMargins (D:Rect)(c:Site)(H:ℕ):Prop :=
  D.xlo+H<c.1 ∧ c.1+H<D.xhi ∧ D.ylo+H<c.2 ∧ c.2+H<D.yhi

theorem box_contained (D:Rect)(c:Site)(h:ℕ):
    boxAround c h⊆D.sites ↔
      D.xlo≤c.1-h ∧ c.1+h≤D.xhi ∧ D.ylo≤c.2-h ∧ c.2+h≤D.yhi:=by
  constructor
  · intro sub
    have low:(c.1-(h:ℤ),c.2-(h:ℤ))∈boxAround c h:=by
      change max (c.1-h-c.1).natAbs (c.2-h-c.2).natAbs≤h
      omega
    have high:(c.1+(h:ℤ),c.2+(h:ℤ))∈boxAround c h:=by
      change max (c.1+h-c.1).natAbs (c.2+h-c.2).natAbs≤h
      omega
    exact ⟨(sub low).1,(sub high).2.1,(sub low).2.2.1,(sub high).2.2.2⟩
  rintro ⟨l,u,b,t⟩ z m
  have bx:(z.1-c.1).natAbs≤h:=le_trans (le_max_left ..) m
  have by':(z.2-c.2).natAbs≤h:=le_trans (le_max_right ..) m
  change _≤z.1 ∧ z.1≤_ ∧ _≤z.2 ∧ z.2≤_
  omega

private theorem scale_gap {a b:ℤ}{n:ℕ}(pos:0<n):
    a*n+1≤b*n ↔ a<b:=by
  have p:0<(n:ℤ):=by exact_mod_cast pos
  constructor
  · intro m
    exact (mul_lt_mul_iff_left₀ p).mp (show a*n<b*n by omega)
  intro h
  have hh:a*n<b*n:=(mul_lt_mul_iff_left₀ p).mpr h
  omega

theorem unbiased_cap_choice (D:Rect)(c:Site)(n H:ℕ)(pos:0<n):
    boxAround (magnify n c) (n*H+1)⊆(Frame.scaleRect D n).sites ↔ strictMargins D c H:=by
  rw [box_contained]
  have low (z t:ℤ):t*n≤z*n-((n*H+1:ℕ):ℤ) ↔ t+H<z:=by
    rw [←scale_gap (n:=n) pos]
    push_cast
    constructor <;> intro q <;> linarith only [q]
  have high (z t:ℤ):z*n+((n*H+1:ℕ):ℤ)≤t*n ↔ z+H<t:=by
    rw [←scale_gap (n:=n) pos]
    push_cast
    constructor <;> intro q <;> linarith only [q]
  exact and_congr (low ..) (and_congr (high ..) (and_congr (low ..) (high ..)))

#print axioms unbiased_cap_choice
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
