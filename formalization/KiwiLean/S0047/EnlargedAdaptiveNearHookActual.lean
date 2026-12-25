import KiwiLean.S0047.EnlargedAdaptiveNearHookTypes
import KiwiLean.S0047.EnlargedAdaptiveHookActual
import KiwiLean.S0047.EnlargedAdaptiveChoice
/-! Exact signed occurrence for all wide near-hooks via a physical marked
band with three deep slots. No index cutoff beyond the original n ≥ 65. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare ColumnLR Cut Marked Finset

theorem near_hook_physical {n m b δ r x h:ℕ} (hm:10≤m) (de:δ≤1) (radd:r=2*b+δ)
    (wide:2*m-1≤x) (pay:2*r+7≤h)
    (T:Tableau n (candidate m b δ)) (μ:YoungDiagram) (V:Tableau n μ)
    (eq:μ=nearColumns h (x-2)):∀p,0<signedMultiplicity T V p:=by
  let k:=2*m-1;let a:=h-(3+2*r);let v:=k-3;let u:=x-2-v
  let L:=nearJoin a (3+2*r) u v
  have a3:3≤a:=by dsimp only [a];omega
  obtain ⟨I,B,C⟩:=near_join_rows a (3+2*r) u v a3 (by omega)
  have outμ:out L=μ:=by rw [eq,C];dsimp only [a,u,v,k] at *;congr 1 <;>omega
  have reg:RegularCyclicShape (m-2) (inn L):=by rw [I];exact near_regular _ _ _ a3
  have size:(wt L).card=candidateBandSize T:=by
    rw [B,hookArms_card,candidateBandSize_eq (by omega:4≤m) de radd T]
    dsimp only [v,k] at *;omega
  apply signed_of_regular_split hm T μ V L outμ reg size
  rw [B];exact hook_physical_band hm de radd (by decide:0<3) (by decide:3≤4) T

theorem all_large_wide_nearhooks (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (wide:2*parityIndex n-1≤μ.rowLen 0) (ht:3≤μ.colLen 0)
    (two:μ.rowLen 1=2) (one:μ.rowLen 2≤1):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n;let x:=μ.rowLen 0;let h:=μ.colLen 0
  have hm:10≤m:=parityIndex_ge_ten hn
  change 2*m-1≤x at wide
  change 3≤h at ht
  have nx:2≤x:=by omega
  have eq:μ=nearColumns h (x-2):=literal_near ht two one
  by_cases zero:r=0
  · have Z:=large_zero_actual n hn zero
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;change h≠1 ∧ x≠1 ∧ ¬(h=2 ∧ μ.rowLen 1≤2);omega
    obtain ⟨s,t⟩:=Z.double_required μ V need
    rintro (_|_) <;>assumption
  have nonexc:0<μ.rowLen 2:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by change 2<h;omega))
  by_cases room:2+2*r≤x
  · have gap:μ.rowLen 1+2*r≤x:=by omega
    obtain ⟨s,t⟩:=large_wide_actual n hn (by omega:0<r) μ V gap room (Or.inl nonexc)
    rintro (_|_) <;>assumption
  have A:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have sum:x+h=n:=by
    have S:μ.card=h+2+(x-2):=(congrArg YoungDiagram.card eq).trans (near_card ..);omega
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
  have G:=near_hook_physical hm (by omega:r%2≤1) (by omega:r=2*(r/2)+r%2)
    wide pay T μ V eq
  intro p;rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p];exact G p

theorem all_large_low_wide (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (wide:2*parityIndex n-1≤μ.rowLen 0) (ht:5≤μ.colLen 0)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have W:rowPrefix μ 4≤2*parityIndex n+3:=by rwa [←Marked.sum_take_rows μ 4]
  have E:rowPrefix μ 4=μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3:=by simp [rowPrefix,sum_range_succ]
  have a:0<μ.rowLen 3:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega:3<μ.colLen 0))
  have b:=μ.rowLen_anti 2 3 (by decide)
  by_cases small:μ.rowLen 1≤1
  · have hook:(1,1)∉μ:=by rw [YoungDiagram.mem_iff_lt_rowLen];omega
    exact all_large_wide_hooks n hn μ V (by omega) (by omega) hook
  · exact all_large_wide_nearhooks n hn μ V wide (by omega) (by omega) (by omega)
#print axioms all_large_low_wide
end
end KiwiLean.S0047
