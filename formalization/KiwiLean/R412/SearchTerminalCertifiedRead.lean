import KiwiLean.R412.SearchTerminalCutCosts

/-! A charged canonicalization bridge for the real dynamic report
readers. GoodRead has only value/validity; the terminal evaluator
requires compact certified tapes. Normalize the actual returned
words, rather than silently assuming reduced encodings. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork

def certifyRead (p : Fraction×ℕ) : Fraction×ℕ :=
  let v:=pack p.1
  (v.1,p.2+v.2+3)

theorem certifyRead_spec (p : Fraction×ℕ) :
    CertifiedTape (certifyRead p).1 ∧ (certifyRead p).1.read=p.1.read :=
  ⟨certified_pack _,pack_read _⟩

theorem certifyRead_good (q : Fraction×ℕ) (r : ℚ) (h : q.1.valid ∧ q.1.read=r) :
    CertifiedTape (certifyRead q).1 ∧ (certifyRead q).1.read=r :=
  ⟨(certifyRead_spec q).1,(certifyRead_spec q).2.trans h.2⟩

theorem certifyRead_work (p : Fraction×ℕ) (W K : ℕ)
    (h : p.1.width≤W) (k : p.2≤K) :
    (certifyRead p).1.width≤W+1 ∧ (certifyRead p).2≤K+invBill W+3 := by
  refine ⟨(pack_window p.1).trans (Nat.add_le_add_right h 1),?_⟩
  have H:=pack_charge p.1 W h
  change p.2+(pack p.1).2+3≤_
  omega

#print axioms certifyRead_good
#print axioms certifyRead_work
end KiwiLean.R412.BitWork
