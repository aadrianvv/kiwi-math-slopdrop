import KiwiLean.S0047.PrefixPairDataCore
namespace KiwiLean.S0047
open Finset
noncomputable section

theorem prefix_agree_cut {n:ℕ} (X Y Z:Multiset ℕ→ℤ) (U:Bool→ℤ)
    (s:Finset (Multiset ℕ)) (p:Bool) (yes:∀i∈s,Y i=Z i):
    prefixGood n X Y U s p=prefixGood n X Z U s p:=by
  have E:energy s (classSize n) Y=energy s (classSize n) Z:=
    sum_congr rfl fun i hi=>congrArg (fun x:ℤ=>(classSize n i:ℤ)*x^2) (yes i hi)
  have C:correlation s (classSize n) (twiceSignedRow p X) Y=correlation s (classSize n) (twiceSignedRow p X) Z:=
    sum_congr rfl fun i hi=>congrArg ((classSize n i:ℤ)*(twiceSignedRow p X i)* ·) (yes i hi)
  dsimp only [prefixGood]
  rw [C,E]

theorem prefix_agree_entries (n:ℕ) (F G:List ℕ→List ℕ→ℤ) (X:Multiset ℕ→ℤ) (U:Bool→ℤ)
    (order:List (Multiset ℕ)) (lim:List ℕ→ℕ) (v:List ℕ)
    (entry:∀u∈order.take (lim v),F v (quickFullRows n u)=G v (quickFullRows n u)):
    prefixPairCheck n F X U order lim v=prefixPairCheck n G X U order lim v:=by
  dsimp only [prefixPairCheck]
  have H(p:Bool):prefixGood n X (fun u=>F v (quickFullRows n u)) U (prefixAt order (lim v)) p=
    prefixGood n X (fun u=>G v (quickFullRows n u)) U (prefixAt order (lim v)) p:=
      prefix_agree_cut _ _ _ _ _ _ (fun u hu=>entry u (List.mem_toFinset.mp hu))
  rw [H,H]

#print axioms prefix_agree_entries
end
end KiwiLean.S0047
