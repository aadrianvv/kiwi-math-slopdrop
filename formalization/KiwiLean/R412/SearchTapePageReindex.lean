import KiwiLean.R412.SearchTapePageRunner

/-! A purely erased reindexing lemma for all dependent physical fields.
When the saved dimensions agree, the original finite-named page and its
normalized indexed port execute the *same* adaptive attempt, including
the fee; no equality of independent optimizing trajectories is needed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Adaptive
variable {X I E L A:Type} {m M N l T t b c:ℕ} {r:E→ℕ}
  {m' M' N' l' T' t' b' c':ℕ} {r':E→ℕ}
abbrev Sender (X E A:Type) (M l:ℕ):=ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded A×ℕ
theorem pageAttempt_reindex (E₁:m=m') (E₂:M=M') (E₃:N=N') (E₄:l=l') (E₅:T=T') (E₆:t=t')
    (E₇:b=b') (E₈:c=c') (E₉:r=r')
    (cart:ClockCart X I m) (cart':ClockCart X I m') (D:ReportDevice X I E L N m r) (D':ReportDevice X I E L N' m' r')
    (hm:0<M) (hm':0<M') (rows:List RawLine) (u:SupplySheet X E (outer m c) M N l T t)
    (u':SupplySheet X E (outer m' c') M' N' l' T' t') (send:Sender X E A M l) (send':Sender X E A M' l')
    (hc:HEq cart cart') (hd:HEq D D') (hu:HEq u u') (hs:HEq send send'):
    pageAttempt cart D hm b c rows u send=pageAttempt cart' D' hm' b' c' rows u' send':=by
  subst m';subst M';subst N';subst l';subst T';subst t';subst b';subst c';subst r'
  rw [eq_of_heq hc,eq_of_heq hd,eq_of_heq hu,eq_of_heq hs]
/-- A terminal closure is reindexed only across the physical count of
colour keys and height tags. There is no decoding by a chosen enum. -/
def senderAt (f:Sender X E A M l) (a:M=M') (b:l=l'):Sender X E A M' l':=a ▸ b ▸ f
theorem senderAt_heq (f:Sender X E A M l) (a:M=M') (b:l=l'):HEq f (senderAt f a b):=by
  subst M';subst l';rfl
#print axioms pageAttempt_reindex
#print axioms senderAt_heq
end KiwiLean.R412.BitWork
