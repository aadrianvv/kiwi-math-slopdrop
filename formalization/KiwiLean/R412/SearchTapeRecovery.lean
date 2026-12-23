import KiwiLean.R412.SearchTapeRecoveryOps

/-! The exact bounded continued-fraction machine on rational tapes. Both
ends of the interval are updated from the previous ends before either is
overwritten. The true operand streams, including both possible early
exits, are exposed for bit accounting. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
structure RecHead where
  k : Word
  now : Fraction
  more : Fraction
  same : Bool
  hit : Bool
  lo : Fraction
  hi : Fraction

def recHead (l u : Fraction) :=
  let k:=floorN l; let k1:=plus k.1 [true]
  let a:=natFrac k.1; let b:=natFrac k1.1
  let s:=leQ l a.1; let z:=leQ a.1 l; let t:=leQ b.1 u
  let L:=gapInverse u k.1; let U:=gapInverse l k.1
  let r : RecHead:=⟨k.1,a.1,b.1,s.1 && z.1,t.1,L.1,U.1⟩
  (r,k.2+k1.2+a.2+b.2+s.2+z.2+t.2+L.2+U.2+12)

theorem recHead_read {l u : Fraction} (lv : l.valid) (uv : u.valid) :
    let r:=(recHead l u).1; let k:=⌊l.read⌋₊
    value r.k=k ∧ r.now.read=(k:ℚ) ∧ r.more.read=(k:ℚ)+1 ∧
    (r.same=true ↔ l.read=(k:ℚ)) ∧ (r.hit=true ↔ (k:ℚ)+1≤u.read) ∧
    r.lo.read=1/(u.read-k) ∧ r.hi.read=1/(l.read-k) := by
  intro r k
  have K : value (floorN l).1=k := floorN_read lv
  have N : (natFrac (floorN l).1).1.read=(k:ℚ) := (natFrac_read _).trans (by rw [K])
  have J : (natFrac (plus (floorN l).1 [true]).1).1.read=(k:ℚ)+1 := by
    rw [natFrac_read,plus_value,K,Nat.cast_add]; rfl
  have E := leQ_read lv (pack_valid (integral (floorN l).1))
  have F := leQ_read (pack_valid (integral (floorN l).1)) lv
  have G := leQ_read (pack_valid (integral (plus (floorN l).1 [true]).1)) uv
  refine ⟨K,N,J,?_,?_,?_,?_⟩
  · change (_ && _)=true ↔ _
    unfold natFrac at *
    rw [Bool.and_eq_true,E,F,N,le_antisymm_iff]
  · change (leQ _ _).1=true ↔ _
    unfold natFrac at *; rw [G,J]
  · change (gapInverse _ _).1.read=_; rw [gapInverse_read uv,K]
  · change (gapInverse _ _).1.read=_; rw [gapInverse_read lv,K]

theorem recHead_ok (l u : Fraction) :
    let r:=(recHead l u).1
    CertifiedTape r.now ∧ CertifiedTape r.more ∧ CertifiedTape r.lo ∧ CertifiedTape r.hi := by
  exact ⟨certified_pack _,certified_pack _,certified_pack _,certified_pack _⟩

def recoverWord : ℕ→Fraction→Fraction→Fraction×ℕ
  | 0,l,_ => (l,1)
  | j+1,l,u =>
      let y:=recHead l u; let h:=y.1
      if h.same then (h.now,y.2+2)
      else if h.hit then (h.more,y.2+3)
      else let v:=recoverWord j h.lo h.hi; let d:=invQ v.1; let p:=shiftNat h.k d.1
           (p.1,y.2+v.2+d.2+p.2+5)

theorem recoverWord_ok (j : ℕ) {l u : Fraction} (lv : CertifiedTape l) :
    CertifiedTape (recoverWord j l u).1 := by
  cases j with
  | zero => exact lv
  | succ j =>
    have H:=recHead_ok l u
    rw [recoverWord]; dsimp only; split
    · exact H.1
    split
    · exact H.2.1
    exact shiftNat_ok .. 

theorem recoverWord_read (j : ℕ) {l u : Fraction} (lv : CertifiedTape l) (uv : CertifiedTape u) :
    (recoverWord j l u).1.read=recoverFuel j l.read u.read := by
  induction j generalizing l u with
  | zero => rfl
  | succ j ih =>
    let h:=(recHead l u).1
    obtain ⟨K,N,J,S,T,L,U⟩:=recHead_read lv.1 uv.1
    obtain ⟨_,_,Lc,Uc⟩:=recHead_ok l u
    rw [recoverWord,recoverFuel]; dsimp only
    by_cases hs : h.same=true
    · rw [ite_eq_left hs,ite_eq_left (S.mp hs)]; exact N
    rw [ite_eq_right hs,ite_eq_right (fun e => hs (S.mpr e))]
    by_cases ht : h.hit=true
    · rw [ite_eq_left ht,ite_eq_left (T.mp ht)]; exact J
    rw [ite_eq_right ht,ite_eq_right (fun e => ht (T.mpr e))]
    change (shiftNat h.k (invQ (recoverWord j h.lo h.hi).1).1).1.read=_
    have W : (invQ (recoverWord j h.lo h.hi).1).1.valid := pack_valid _
    rw [shiftNat_read _ W,invQ_read,ih Lc Uc]
    change (value h.k:ℚ)+(recoverFuel j h.lo.read h.hi.read)⁻¹=_
    change value h.k=_ at K; change h.lo.read=_ at L; change h.hi.read=_ at U
    rw [K,L,U]

#print axioms recHead_read
#print axioms recoverWord_read
#print axioms recoverWord_ok
end KiwiLean.R412.BitWork
