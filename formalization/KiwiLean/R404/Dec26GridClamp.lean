import KiwiLean.R404.Dec26DualFrame


/-! Ordinary finite Hex on every translated rectangle, not just squares.
Clamping the coordinates of a true square onto the rectangle sends every
triangular edge either to an edge or to a stationary vertex. Hence a
sampled color path projects to a path of the original color. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead
open scoped Classical
noncomputable section

def clamp (a b l h:ℤ)(z:Site):Site:=(a+min z.1 (b-a),l+min z.2 (h-l))

private theorem coordinate_grid {f g:ℤ→ℤ}
    (fp:∀x,f (x+1)=f x ∨ f (x+1)=f x+1)
    (gp:∀x,g (x+1)=g x ∨ g (x+1)=g x+1)
    {x y u v:ℤ}(h:adjacent (x,y) (u,v)):
    (f x,g y)=(f u,g v) ∨ adjacent (f x,g y) (f u,g v):=by
  have fm (a:ℤ): f (a-1)=f a ∨ f (a-1)=f a-1:=by
    have d:=fp (a-1)
    rw [sub_add_cancel] at d
    omega
  have gm (a:ℤ): g (a-1)=g a ∨ g (a-1)=g a-1:=by
    have d:=gp (a-1)
    rw [sub_add_cancel] at d
    omega
  rcases (Frame.enum_adjacent ..).mp h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases fp x with e|e
    · exact Or.inl (Prod.ext e.symm rfl)
    exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inl ⟨e,rfl⟩)))
  · rcases fm x with e|e
    · exact Or.inl (Prod.ext e.symm rfl)
    exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inl ⟨e,rfl⟩))))
  · rcases gp y with e|e
    · exact Or.inl (Prod.ext rfl e.symm)
    exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,e⟩)))))
  · rcases gm y with e|e
    · exact Or.inl (Prod.ext rfl e.symm)
    exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,e⟩))))))
  · rcases fp x with ex|ex <;>rcases gm y with ey|ey
    · exact Or.inl (Prod.ext ex.symm ey.symm)
    · exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ex,ey⟩))))))
    · exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inl ⟨ex,ey⟩)))
    exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ex,ey⟩)))))))
  rcases fm x with ex|ex <;>rcases gp y with ey|ey
  · exact Or.inl (Prod.ext ex.symm ey.symm)
  · exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inl ⟨ex,ey⟩)))))
  · exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inl ⟨ex,ey⟩))))
  exact (Or.inr ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ex,ey⟩))))))))

theorem clamp_edge (a b l h:ℤ){X Y:Site}(step:adjacent X Y):
    clamp a b l h X=clamp a b l h Y ∨ adjacent (clamp a b l h X) (clamp a b l h Y):=by
  obtain ⟨x,y⟩:=X
  obtain ⟨u,v⟩:=Y
  exact coordinate_grid (f:=fun t=>a+min t (b-a)) (g:=fun t=>l+min t (h-l))
    (fun t=>by omega) (fun t=>by omega) step

theorem map_walk_eq {U V:Set Site}{x y:Site}(p:Walk U x y)(f:Site→Site)
    (maps:∀z∈U,f z∈V)(step:∀x y,adjacent x y→ f x=f y ∨ adjacent (f x) (f y)):
    Walk V (f x) (f y):=by
  obtain ⟨m,r⟩:=p
  induction r with
  | refl => exact Walk.refl (maps _ m)
  | @tail a b _ e ih =>
    rcases step a b e.1 with h|h
    · rw [←h];exact ih
    exact ih.tail h (maps b e.2)

#print axioms clamp_edge
end
end KiwiLean.R404.Triangular.Drive.BankDual
