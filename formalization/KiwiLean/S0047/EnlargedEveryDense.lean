import KiwiLean.S0047.EnlargedAllDenseActual
/-! An explicit, inspectable dense-target criterion on the very tableau used
for the ranked result. A uniform n≥275 suffices for the relevant index. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ShortTail ShortTail.Greedy

def denseEight (μ:YoungDiagram) (r:ℕ):Prop :=
  match μ.transpose.rowLens.take 8 with
  | h₁::h₂::pre => 3≤h₁ ∧ 2≤h₂ ∧ bigPairRoom ((h₁-3)::(h₂-2)::pre)<r
  | _=>False

theorem index_ge_twenty_two {n:ℕ} (H:275≤n):22≤parityIndex n:=by
  by_cases e:n%2=0
  · have c:Compatible n 23:=by change 276≤n ∧ 0=n%2;omega
    exact Nat.le_trans (by decide : 22≤23) (parityIndex_maximal c)
  · have c:Compatible n 22:=by change 253≤n ∧ 1=n%2;omega
    exact parityIndex_maximal c

theorem large_dense_at_index (n:ℕ) (hn:65≤n) (index:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (H:denseEight μ (armRadius n)):
    0<signedMultiplicity (largeTableau n hn) V true ∧ 0<signedMultiplicity (largeTableau n hn) V false:=by
  let m:=parityIndex n;let r:=armRadius n
  have B:=index_radius_window hn
  have R:r≤Medium.radius m:=by
    unfold Medium.radius;change (m%2=1→2*r<m+1)∧(m%2=0→2*r<3*m+6) at B
    split <;>omega
  have A:μ.card=(staircase m).card+2*r:=by
    have G:μ.card=n:=by simpa using (Fintype.card_congr V).symm
    rw [G,staircase_card];exact index_decomposition hn
  unfold denseEight at H
  split at H
  · rename_i h₁ h₂ pre E
    have P:=ColumnLR.both_of_dense μ index R A pre E H.1 H.2.1 (Nat.not_le_of_gt H.2.2)
    exact ⟨(P true).2 n (largeTableau n hn) V,(P false).2 n (largeTableau n hn) V⟩
  · contradiction

theorem large_dense_actual (n:ℕ) (hn:275≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (H:denseEight μ (armRadius n)):
    0<signedMultiplicity (largeTableau n (by omega)) V true ∧ 0<signedMultiplicity (largeTableau n (by omega)) V false:=
  large_dense_at_index n (by omega) (index_ge_twenty_two hn) μ V H
#print axioms large_dense_actual
end
end KiwiLean.S0047
