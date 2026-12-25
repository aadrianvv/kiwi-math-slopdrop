import KiwiLean.S0047.EnlargedAdaptiveHookBand
import KiwiLean.S0047.EnlargedAllWideActual
import KiwiLean.S0047.EnlargedZeroActual
/-! An actual all-intermediate-degree conclusion: every hook of height
at least three and width at least 2m-3 occurs in both signed squares.
Here m is the exact parity-compatible index of n; no further
geometry, parameter certificates, or sign hypotheses remain. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare Cut Marked

theorem all_large_wide_hooks (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (wide:2*parityIndex n-3≤μ.rowLen 0) (ht:3≤μ.colLen 0) (hook:(1,1)∉μ):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n;let x:=μ.rowLen 0;let h:=μ.colLen 0
  have hm:10≤m:=parityIndex_ge_ten hn
  change 2*m-3≤x at wide
  change 3≤h at ht
  have nx:2≤x:=by omega
  have eq:μ=hookArms (x-1) (h-1):=eq_hookArms (by change x=x-1+1;omega) (by change h=h-1+1;omega) hook
  by_cases zero:r=0
  · have Z:=large_zero_actual n hn zero
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;change h≠1 ∧ x≠1 ∧ ¬(h=2 ∧ μ.rowLen 1≤2);omega
    obtain ⟨s,t⟩:=Z.double_required μ V need
    rintro (_|_) <;>assumption
  have thin:μ.rowLen 1≤1:=by by_contra! L;exact hook (YoungDiagram.mem_iff_lt_rowLen.mpr L)
  have nonexc:0<μ.rowLen 2:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by change 2<h;omega))
  by_cases room:2+2*r≤x
  · have gap:μ.rowLen 1+2*r≤x:=by omega
    obtain ⟨s,t⟩:=large_wide_actual n hn (by omega:0<r) μ V gap room (Or.inl nonexc)
    rintro (_|_) <;>assumption
  have A:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have sum:x+h=n+1:=by
    have S:μ.card=(x-1)+(h-1)+1:=(congrArg YoungDiagram.card eq).trans (hookArms_card ..);omega
  have ar:n=m*(m+1)/2+2*r:=index_decomposition hn
  have rad:=index_radius_window hn
  change (m%2=1→2*r<m+1)∧(m%2=0→2*r<3*m+6) at rad
  have bound:2*r≤3*m+4:=by
    by_cases E:m%2=0
    · have R:=rad.2 E;omega
    · have R:=rad.1 (by omega);omega
  have mul:10*m≤m*(m+1):=by
    have L:=Nat.mul_le_mul_right m (by omega:10≤m+1)
    simpa only [Nat.mul_comm m (m+1)] using L
  have pay:2*r+7≤h:=by omega
  have E:candidate m (r/2) (r%2)=largeDiagram n hn:=by
    rw [candidate_eq_enlarged _ _ _ (by omega)]
    unfold largeDiagram
    congr 1 ;omega
  let T:Tableau n (candidate m (r/2) (r%2)):=E.symm ▸ largeTableau n hn
  have G:=high_hook_physical hm (by omega:r%2≤1) (by omega:r=2*(r/2)+r%2)
    wide pay T μ V eq
  intro p;rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p];exact G p
#print axioms all_large_wide_hooks
end
end KiwiLean.S0047
