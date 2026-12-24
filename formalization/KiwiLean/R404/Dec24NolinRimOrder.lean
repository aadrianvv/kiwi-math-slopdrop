import KiwiLean.R404.Dec24NolinEdgeLanding
/-! The exact cyclic-order key has no ties on six disjoint paths.  Its
piecewise affine coordinate traverses the four oriented sides of the actual
oblique rhombus once. This remains true when two uncoloured outer markers
agree: the internal disjointness makes their final edge midpoints distinct. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Function
private def indexXY (T X Y:ℤ):ℤ:=
 if Y= -T then X+T else if X=T then 2*T+(Y+T)
 else if Y=T then 4*T+(T-X) else 6*T+(T-Y)
private theorem full_rim {X Y T:ℤ}(h:max |X| |Y|=T) :
  (-T≤X ∧ X≤T) ∧ (-T≤Y ∧ Y≤T) ∧ (X= -T ∨ X=T ∨ Y= -T ∨ Y=T) := by
  have x:=abs_le.mp ((le_max_left _ _).trans_eq h)
  have y:=abs_le.mp ((le_max_right _ _).trans_eq h)
  refine ⟨x,y,?_⟩
  rcases le_total |X| |Y| with b|b
  · rw [max_eq_right b] at h
    by_cases v:0≤Y
    · rw [abs_of_nonneg v] at h;omega
    · rw [abs_of_neg (not_le.mp v)] at h;omega
  · rw [max_eq_left b] at h
    by_cases v:0≤X
    · rw [abs_of_nonneg v] at h;omega
    · rw [abs_of_neg (not_le.mp v)] at h;omega
private theorem index_injective {T X Y U V:ℤ}(one:max |X| |Y|=T)(two:max |U| |V|=T)
    (eq:indexXY T X Y = indexXY T U V) : X=U ∧ Y=V := by
  obtain ⟨⟨xL,xH⟩,⟨yL,yH⟩,rim1⟩:=full_rim one
  obtain ⟨⟨uL,uH⟩,⟨vL,vH⟩,rim2⟩:=full_rim two
  unfold indexXY at eq
  split_ifs at eq <;> omega

theorem rimIndex_injective (c:Site)(t:ℕ){v u:Site}
    (one:latticeDist c v=t)(two:latticeDist c u=t)(same:rimIndex c t v=rimIndex c t u) : v=u := by
  have lev (a:Site)(h:latticeDist c a=t):max |a.1-c.1| |a.2-c.2|=(t:ℤ):=by
    have H:=congrArg (fun n:ℕ=>(n:ℤ)) h
    simpa [latticeDist,siteRadius,Int.natCast_natAbs] using H
  obtain ⟨x,y⟩:=index_injective (lev v one) (lev u two) same
  exact Prod.ext (by omega) (by omega)

theorem disjoint_landing_ne {c:Site}{r t:ℕ}{V W:Set Site}(p:AxialPath c r t V)(q:AxialPath c r t W)
    (dis:Disjoint (V∩axialInterior c r t) (W∩axialInterior c r t)):
    landingIndex c t p.last p.leave≠landingIndex c t q.last q.leave := by
  intro eq;exact distinct_midpoints p q dis (rimIndex_injective _ _ (midpoint_on_rim p) (midpoint_on_rim q) eq)
#print axioms rimIndex_injective
#print axioms disjoint_landing_ne
end KiwiLean.R404.Triangular.OrdinaryArms
