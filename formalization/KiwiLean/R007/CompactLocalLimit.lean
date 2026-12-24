import KiwiLean.R007.TerminalBridgeWeight
import Mathlib.Topology.Sequences
/-! A compact-uniform local CLT on the *moving lattice*, needed
when the residual target comes from a second random array. It is
not restricted to any single convergent target. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem uniform_moving_lattice (x v:ℕ→ℕ→ℝ) (g:ℝ→ℝ) (hg:Continuous g)
    (H:∀ (j n:ℕ→ℕ), StrictMono j → ∀ ξ:ℝ,
      Tendsto (fun k=>x (j k) (n k)) atTop (𝓝 ξ) →
      Tendsto (fun k=>v (j k) (n k)) atTop (𝓝 (g ξ)))
    (K:Set ℝ) (hK:IsCompact K) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ j in atTop, ∀ n, x j n∈K → |v j n-g (x j n)|<ε := by
  by_contra! h
  obtain ⟨j,hj,Hj⟩:=extraction_of_frequently_atTop h
  choose n hn he using Hj
  obtain ⟨ξ,_,l,hl,Hl⟩:=hK.tendsto_subseq hn
  have Hx : Tendsto (fun k=>x (j (l k)) (n (l k))) atTop (𝓝 ξ) := Hl
  have Hv := H (j ∘ l) (n ∘ l) (hj.comp hl) ξ Hx
  have Hg := (hg.tendsto ξ).comp Hx
  have lim : Tendsto (fun k=>|v (j (l k)) (n (l k))-g (x (j (l k)) (n (l k)))|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,abs_zero] using (Hv.sub Hg).abs
  rcases (lim.eventually (gt_mem_nhds hε)).exists with ⟨k,hk⟩
  exact (not_lt_of_ge (he (l k))) hk

theorem terminal_compact_uniform (N b:ℕ→ℕ) (p:∀k,Fin (2*N k)→unitInterval)
    (hN:∀k,1≤N k) (hdiv:Tendsto N atTop atTop)
    {δ ρ a B:ℝ} (hδ:0<δ) (hρ:0<ρ) (ha:0<a) (hB:0<B)
    (hp:∀k i,δ≤(p k i:ℝ)) (hr:∀k i,ρ≤1-(p k i:ℝ))
    (hw:∀k i,a≤scaleWeights (N k) (b k) i) (hW:∀k i,scaleWeights (N k) (b k) i≤B)
    (K:Set ℝ) (hK:IsCompact K) (ε:ℝ) (hε:0<ε) :
    let x (j n:ℕ):=(chargeMean (b j) (p j)-(n:ℝ))/terminalSd (N j) (b j) (p j)
    ∀ᶠ j in atTop, ∀n, x j n∈K →
      |terminalSd (N j) (b j) (p j)*(chargeLaw (b j) (p j)).real {n}-normalDensity (x j n)|<ε := by
  intro x
  apply uniform_moving_lattice x (fun j n=>terminalSd (N j) (b j) (p j)*(chargeLaw (b j) (p j)).real {n}) normalDensity
    (by unfold normalDensity;fun_prop) _ K hK ε hε
  intro j n hj ξ hξ
  exact terminal_local_limit (N ∘ j) (b ∘ j) n (fun k=>p (j k)) (fun k=>hN (j k))
    (hdiv.comp hj.tendsto_atTop) hδ hρ ha hB (fun k=>hp (j k)) (fun k=>hr (j k))
    (fun k=>hw (j k)) (fun k=>hW (j k)) hξ

#print axioms terminal_compact_uniform
end KiwiLean.R007.BlockFourier
