import KiwiLean.R007.ExactMacroMinPrice
import KiwiLean.R007.TerminalBridgeSplit
/-! Anti-concentration of the minimum of any number of genuine truncated
Boltzmann cuts. The free positive wing is split internally at the
earliest inspected cut. Neither an independence assumption for a
post-selected wing nor an extra factor for the number of cuts occurs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real Set
open scoped ENNReal NNReal Classical

def truncCap (b k:ℕ){r:ℕ}(x:Fin r→ℕ):ℕ := ∑i, min k ((b+1)+i.val)*x i

theorem split_cap {b m w k:ℕ} (h:b+m≤k) (x:Fin m→ℕ) (y:Fin w→ℕ):
    truncCap b k (Fin.append x y)= blockCharge (b+1) x + truncCap (b+m) k y :=by
  unfold truncCap blockCharge;rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [min_eq_right (by have:=i.isLt;omega)]
  · apply sum_congr rfl;intro i _;congr 2;omega

theorem physical_block_min_price {Ω D:Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] [Fintype D] [Nonempty D]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (g:Ω→D→ℤ) (k:D→ℕ)
    (u:ℤ)(s:ℕ)(M:ℝ)(mp:0<M)(C:ℝ)(N b w:ℕ)(np:1≤N)(bounded:((b+2*N:ℕ):ℝ)≤C*M)
    (late:∀i,b+2*N≤k i):
    let q:=boltzTilt M mp;let r:=exp (-C)
    let A:=(sqrt (128*Real.pi/r)+(2*Real.pi)*(1/(r/64)^2))/((N:ℝ)*sqrt N*(2*Real.pi))
    let out:=fun z:Ω×(Fin (2*N+w)→ℕ)=>univ.inf' univ_nonempty (fun i=>g z.1 i+(truncCap b (k i) z.2:ℤ))
    (μ.prod (bridgePacket q b (2*N+w))) {z|u≤out z ∧ out z≤u+s}≤(s+1:ℝ≥0∞)*ENNReal.ofReal A:=by
  intro q r A out
  let V:=bridgePacket q b (2*N)
  let W:=bridgePacket q (b+2*N) w
  let S:=fun z:(Ω×(Fin w→ℕ))×(Fin (2*N)→ℕ) =>(z.1.1,Fin.append z.2 z.1.2)
  have sw:MeasurePreserving Prod.swap (W.prod V) (V.prod W):=Measure.measurePreserving_swap
  have P:MeasurePreserving S ((μ.prod W).prod V) (μ.prod (bridgePacket q b (2*N+w))) :=
    ((MeasurePreserving.id μ).prod ((append_shifted q b (2*N) w).comp sw)).comp (measurePreserving_prodAssoc μ W V)
  let G:=fun z:Ω×(Fin w→ℕ)=>fun i=>g z.1 i+(truncCap (b+2*N) (k i) z.2:ℤ)
  let E:={z:Ω×(Fin (2*N+w)→ℕ)|u≤out z ∧ out z≤u+s}
  have eq:S ⁻¹' E={z:(Ω×(Fin w→ℕ))×(Fin (2*N)→ℕ)|
      let m:=univ.inf' univ_nonempty (fun i=>G z.1 i+(blockCharge (b+1) z.2:ℤ))
      u≤m ∧ m≤u+s}:=by
    ext z
    have H:out (S z)=univ.inf' univ_nonempty (fun i=>G z.1 i+(blockCharge (b+1) z.2:ℤ)):=by
      unfold out;congr 1;funext i
      dsimp [S,G];rw [split_cap (late i),Nat.cast_add];ring
    change (u≤out (S z) ∧ out (S z)≤u+s)↔_;rw [H];rfl
  change (μ.prod (bridgePacket q b (2*N+w))) E ≤ _
  rw [←P.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet,eq]
  exact block_min_price (μ.prod W) G (measurable_of_countable _) u s M mp C N b np bounded

#print axioms physical_block_min_price
end KiwiLean.R007.BlockFourier.EndpointPacket

