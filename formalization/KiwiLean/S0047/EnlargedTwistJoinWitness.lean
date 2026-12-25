import KiwiLean.S0047.EnlargedTwistJoinCuts
/-! A concrete witnessing three-block word reads the chosen actual
coordinates on both ordered cut masks. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation Equiv Finset
variable {t m b d:ℕ}
def witnessThree (u:Fin t→Fin d)(v:Fin m→Fin d)(w:Fin b→Fin d):Fin ((t+m)+b)→Fin d:=
  joinPositions (twistSplitEquiv (t+m) b) (joinPositions (twistSplitEquiv t m) u v) w

theorem witness_top (u:Fin t→Fin d)(v:Fin m→Fin d)(w:Fin b→Fin d)(i:Fin t):
    witnessThree u v w (topLabels t m b i)=u i:=by
  change witnessThree u v w (Fin.castAdd b (Fin.castAdd m i))=u i
  simp [witnessThree,joinPositions,twistSplitEquiv]

theorem witness_mid (u:Fin t→Fin d)(v:Fin m→Fin d)(w:Fin b→Fin d)(i:Fin m):
    witnessThree u v w (Fin.castAdd b (Fin.natAdd t i))=v i:=by
  simp [witnessThree,joinPositions,twistSplitEquiv]

theorem witness_bottom (u:Fin t→Fin d)(v:Fin m→Fin d)(w:Fin b→Fin d)(i:Fin b):
    witnessThree u v w (bottomLabels t m b i)=w i:=by
  change witnessThree u v w (Fin.natAdd (t+m) i)=w i
  simp [witnessThree,joinPositions,twistSplitEquiv]

theorem witness_three_cuts (u:Fin t→Fin d)(v:Fin m→Fin d)(w:Fin b→Fin d)
    (W:Fin d→ℕ)(T₁ T₂:ℕ)(ord:T₁≤T₂)
    (uLo:∀i,W (u i)<T₁)(vLo:∀i,W (v i)<T₂)(vHi:∀i,T₁≤W (v i))(wHi:∀i,T₂≤W (w i)):
    let z:=witnessThree u v w
    (∀ i j,j∈threeCuts t m b i→W (z j)<(if i then T₂ else T₁)) ∧
    (∀ i j,j∉threeCuts t m b i→(if i then T₂ else T₁)≤W (z j)):=by
  dsimp only
  have P (j:Fin ((t+m)+b)): (j.val<t→W (witnessThree u v w j)<T₁) ∧
      (t≤j.val→j.val<t+m→T₁≤W (witnessThree u v w j) ∧ W (witnessThree u v w j)<T₂) ∧
      (t+m≤j.val→T₂≤W (witnessThree u v w j)):=by
    refine ⟨?_,?_,?_⟩
    · intro h
      let i:Fin t:=⟨j.val,h⟩
      have E:j=topLabels t m b i:=Fin.ext rfl
      rw [E,witness_top];exact uLo i
    · intro lo hi
      let i:Fin m:=⟨j.val-t,by omega⟩
      have E:j=Fin.castAdd b (Fin.natAdd t i):=by
        apply Fin.ext;change j.val=t+(j.val-t);omega
      rw [E,witness_mid];exact ⟨vHi i,vLo i⟩
    · intro lo
      let i:Fin b:=⟨j.val-(t+m),by omega⟩
      have E:j=bottomLabels t m b i:=by apply Fin.ext;change j.val=t+m+(j.val-(t+m));omega
      rw [E,witness_bottom];exact wHi i
  constructor
  · intro i j h
    cases i
    · exact (P j).1 ((mem_three_top j).mp h)
    · have h':j.val<t+m:=(mem_split_foot j).mp h
      by_cases small:j.val<t
      · exact ((P j).1 small).trans_le ord
      · exact ((P j).2.1 (by omega) h').2
  · intro i j h
    cases i
    · have h':t≤j.val:=by simpa only [mem_three_top,not_lt] using h
      by_cases small:j.val<t+m
      · exact ((P j).2.1 h' small).1
      · exact ord.trans ((P j).2.2 (by omega))
    · have h':t+m≤j.val:=by
        change j∉foot (twistSplitEquiv (t+m) b) at h
        simpa only [mem_split_foot,not_lt] using h
      exact (P j).2.2 h'

#print axioms witness_three_cuts
end
end KiwiLean.S0047.IntervalPacket
