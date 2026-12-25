import KiwiLean.R404.RingRoughTransitColor

/-! The missing exterior pairing prohibits joining any two same-colour
tips outside the first inner layer. The opposite pair can always be
joined through the free core including that layer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock
open scoped Classical

def diskColor (R : ℝ) (s : ℕ) (u : Config) (b : Bool) :=
  {z | z ∈ inside R ∧ z ∉ boxAround 0 s ∧ u z = b}

variable {R : ℝ} {s : ℕ} {u : Config}

theorem Routes.no_link (A : Routes R s u) (room : boxAround 0 (s+1) ⊆ inside R)
    {i j : Fin 4} (ne : i ≠ j) (same : parityColor A.first i = parityColor A.first j) :
    ¬Walk (diskColor R (s+1) u (parityColor A.first i)) (A.last i) (A.last j) := by
  let V (b : Bool) := {z | z ∈ inside R ∧ (z ∈ boxAround 0 (s+1) ∨ u z = b)}
  have pair (a b : Fin 4) (eq : parityColor A.first a = parityColor A.first b) :
      Walk (V (parityColor A.first a)) (A.last a) (A.last b) := by
    have link := walk_boxAround (center:=0) (r:=s+1) (A.rim a).le (A.rim b).le
    have leg (i : Fin 4) (col : parityColor A.first i = parityColor A.first a) :
        Walk (V (parityColor A.first a)) (A.start i) (A.last i) := by
      refine (A.path i).mono ?_
      exact fun z hz => ⟨(A.sub i hz).1,.inr ((A.color i z hz).trans col)⟩
    exact (leg a rfl).symm.trans ((link.mono (V:=V (parityColor A.first a))
      (fun _ hz => ⟨room hz,.inl hz⟩)).trans (leg b eq.symm))
  have split (b d : Bool) (diff : b ≠ d) :
      Disjoint (diskColor R (s+1) u b) (V d) := by
    apply disjoint_left.mpr
    rintro z ⟨_,out,bright⟩ ⟨_,near | dark⟩
    · exact out near
    exact diff (bright.symm.trans dark)
  have dark : parityColor A.first 0 ≠ parityColor A.first 1 := by cases A.first <;> decide
  have one : ¬Walk (diskColor R (s+1) u (parityColor A.first 0)) (A.last 0) (A.last 2) :=
    fun p => A.cyclic ⟨_,_,fun _ h => h.1,fun _ h => h.1,split _ _ dark,p,pair 1 3 rfl⟩
  have two : ¬Walk (diskColor R (s+1) u (parityColor A.first 1)) (A.last 1) (A.last 3) :=
    fun p => A.cyclic ⟨_,_,fun _ h => h.1,fun _ h => h.1,(split _ _ dark.symm).symm,pair 0 2 rfl,p⟩
  intro p
  fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact one p | exact one p.symm | exact two p | exact two p.symm | exact dark same | exact dark same.symm

#print axioms Routes.no_link
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
