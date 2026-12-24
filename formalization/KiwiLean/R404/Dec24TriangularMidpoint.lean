import KiwiLean.R404.TriangularModel
/-! An edge of the triangular lattice is determined, up to orientation,
by its doubled midpoint. The coordinate parities distinguish its three
unoriented directions, even in the acute oblique basis. -/
namespace KiwiLean.R404.Triangular.OrdinaryArms
private def Forward (a b:Site) : Prop :=
  (b.1=a.1+1 ∧ b.2=a.2) ∨ (b.1=a.1 ∧ b.2=a.2+1) ∨ (b.1=a.1+1 ∧ b.2=a.2-1)
private theorem forward_or_reverse {a b:Site}(h:adjacent a b) : Forward a b ∨ Forward b a := by
  unfold Forward
  rcases h with ⟨d,y⟩|⟨x,d⟩|⟨sum,d⟩ <;> rcases (abs_eq (by norm_num : (0:ℤ)≤1)).mp d with pos|neg <;> omega
private theorem forward_unique {a b x y:Site}(p:Forward a b)(q:Forward x y)(eq:a+b=x+y) :
    a=x ∧ b=y := by
  have h:=congrArg Prod.fst eq;have k:=congrArg Prod.snd eq
  change a.1+b.1=x.1+y.1 at h;change a.2+b.2=x.2+y.2 at k
  rcases p with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rcases q with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    exact ⟨Prod.ext (by omega) (by omega),Prod.ext (by omega) (by omega)⟩
theorem adjacent_midpoint_unique {a b x y:Site}(p:adjacent a b)(q:adjacent x y)(eq:a+b=x+y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  rcases forward_or_reverse p with p|p <;> rcases forward_or_reverse q with q|q
  · exact Or.inl (forward_unique p q eq)
  · exact Or.inr (forward_unique p q (eq.trans (add_comm _ _)))
  · exact Or.inr (forward_unique p q ((add_comm _ _).trans eq)).symm
  · exact Or.inl (forward_unique p q ((add_comm _ _).trans (eq.trans (add_comm _ _)))).symm
#print axioms adjacent_midpoint_unique
end KiwiLean.R404.Triangular.OrdinaryArms
