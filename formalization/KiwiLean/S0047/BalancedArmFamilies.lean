import KiwiLean.S0047.BalancedArmSeedEvidence

namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

theorem admissible_good_of (seeds : ShortArmSeeds) (a b c d:ℕ) (H:size a b c d%2=1 ∨ (a%2=0∧b%2=0∧c%2=0∧d%2=0)) : Good a b c d :=by
  let ap:Fin 2:=⟨a%2,by omega⟩;let bp:Fin 2:=⟨b%2,by omega⟩;let cp:Fin 2:=⟨c%2,by omega⟩;let dp:Fin 2:=⟨d%2,by omega⟩
  have h:size ap bp cp dp%2=1 ∨ size ap bp cp dp=0:=by
    dsimp [ap,bp,cp,dp,size] at *;rcases H with h|⟨h,j,k,l⟩ <;> omega
  have h0:=seeds.mask ap bp cp dp h
  have h1:=join_many (by decide) h0 seeds.p₁ (a/2)
  have h2:=join_many (by decide) h1 seeds.p₂ (b/2)
  have h3:=join_many (by decide) h2 seeds.p₃ (c/2)
  have h4:=join_many (by decide) h3 seeds.p₄ (d/2)
  dsimp only [ap,bp,cp,dp] at h4
  simp only [Nat.mul_zero,Nat.add_zero] at h4
  simpa only [show a%2+a/2*2=a by omega,show b%2+b/2*2=b by omega,
    show c%2+c/2*2=c by omega,show d%2+d/2*2=d by omega] using h4

/-- Literal ordinary support, independently of target orientation. The even
condition is sufficient; it does not assert other even targets are absent. -/
theorem balanced_short_support_of (seeds : ShortArmSeeds) (r:ℕ) (μ:YoungDiagram) (sizeμ:μ.card=r) (ht:μ.colLen 0≤4)
    (admit:r%2=1 ∨ ∀i,μ.rowLen i%2=0) : SomeSign (balance r) μ :=by
  let a:=μ.rowLen 0-μ.rowLen 1;let b:=μ.rowLen 1-μ.rowLen 2;let c:=μ.rowLen 2-μ.rowLen 3;let d:=μ.rowLen 3
  have E:four a b c d=μ:=four_represents μ ht
  have N:size a b c d=r := (four_card a b c d).symm.trans ((congrArg YoungDiagram.card E).trans sizeμ)
  have p:size a b c d%2=1 ∨ (a%2=0∧b%2=0∧c%2=0∧d%2=0):=by
    rcases admit with h|h
    · exact Or.inl (N ▸ h)
    · right;have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;dsimp [a,b,c,d];omega
  have M:=admissible_good_of seeds _ _ _ _ p
  change SomeSign (balance (size a b c d)) (four a b c d) at M
  rwa [N,E] at M


#print axioms balanced_short_support_of

end
end KiwiLean.S0047.Shape.ArmPacket
