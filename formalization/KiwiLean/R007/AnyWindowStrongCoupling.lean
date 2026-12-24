import KiwiLean.R007.LocalPaddedDecoder
/-! An arbitrary terminal window needs no separate path CLT. Add
fictitious independent geometric letters only beyond its upper end,
couple one dyadic block of less than twice the window length, then
retain the true physical marginals of the original window and of the
entire externally marked white-noise experiment. The same envelope
controls all intermediate prefixes, for every even p≥96. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
/-- The extra draw is a single independent unit uniform. The original
marked white space and its complete sigma-algebra are unchanged. -/
theorem terminal_window_path {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (n origin:ℕ)(hn:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1)
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let W:=fun w:Ω=>fun i:Fin n=>J (weightedCellLoad origin i.val h) w
    let Q:=P.prod (volume:Measure unitInterval)
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ),
      Measurable (Function.uncurry sample) ∧
       let out:=fun z:Ω×unitInterval=>sample (W z.1) z.2
       MeasurePreserving (fun z=>(out z).1) Q (blockLaw (windowRates h hp)) ∧
       (∀ᵐz ∂Q,0≤(out z).2 ∧ ∀t≤n,|pref (observedError h hp (out z).1 (W z.1)) t|≤(out z).2) ∧
       ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(out z).2^p) Q ∧
         (∫z,(out z).2^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p:=by
  intro W Q
  obtain ⟨sample,meas,Z⟩:=local_padded_sampler n hn h hp cap
  have H:MeasurePreserving W P (normalCells (windowVars h hp) n):=physical_white_cells J hJ origin n h hp
  exact ⟨sample,meas,Z P W H⟩

#print axioms terminal_window_path
end KiwiLean.R007.BlockApprox
