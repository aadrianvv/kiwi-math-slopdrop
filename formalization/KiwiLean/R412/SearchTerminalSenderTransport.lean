import KiwiLean.R412.SearchTapeSenderCastBase
/-! Read through an erased dependent dimension transport without
rewriting any other occurrence of a raw candidate's dimension. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
variable {X E A : Type} {M M' l l' : ℕ}

theorem senderAt_apply (f : Sender X E A M l) (a : M=M') (b : l=l')
    (q : ReportStore X E) (rows : List (Fin (l'+4)×SplitRows X M')) :
    senderAt f a b q rows=f q (cast (congrArg₂ (fun m j=>List (Fin (j+4)×SplitRows X m)) a b).symm rows) := by
  subst M'
  subst l'
  rfl

#print axioms senderAt_apply
end KiwiLean.R412.BitWork
