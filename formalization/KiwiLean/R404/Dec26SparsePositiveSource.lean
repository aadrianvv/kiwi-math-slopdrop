import KiwiLean.R404.Dec26PhysicalPositivePatterns
import KiwiLean.R404.Dec26CommonPositiveMultiple
/-! Express a full mixed finite panel in terms of just joint original
open-segment prices. No limiting cluster measures or common loop
coupling enter this finite-programme step. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology BigOperators
noncomputable section

def WhitePatternPrices (μ:Measure Config):Prop:=∀{I:Type}[Fintype I](U:I→WhitePattern),
  ∃z:ℝ,Tendsto (fun n=>μ.real {ω|∀i,ω∈(U i).event n}) atTop (𝓝 z)

def PricedOrTiny (μ:Measure Config)(E:ℕ→Set Config):Prop:=
  (∃U:WhitePattern,∀n,E n=U.event n) ∨ Tendsto (fun n=>μ.real (E n)) atTop (𝓝 0)

theorem priced_at_multiple {μ:Measure Config}{E:ℕ→Set Config}(known:PricedOrTiny μ E){k:ℕ}(kp:0<k):
    PricedOrTiny μ (fun n=>E (k*n)):=by
  rcases known with ⟨U,eq⟩|gone
  · exact Or.inl ⟨U.atScale kp,fun n=>(eq (k*n)).trans (U.event_atScale kp n).symm⟩
  apply Or.inr
  apply gone.comp
  apply tendsto_atTop.mpr
  intro T
  filter_upwards [eventually_ge_atTop T] with n nn
  exact nn.trans (Nat.le_mul_of_pos_left n kp)

theorem joint_of_priced_or_tiny {I:Type}[Fintype I](μ:Measure Config)[IsFiniteMeasure μ]
    (pay:WhitePatternPrices μ)(E:I→ℕ→Set Config)(known:∀i,PricedOrTiny μ (E i)):
    ∃z:ℝ,Tendsto (fun n=>μ.real {ω|∀i,ω∈E i n}) atTop (𝓝 z):=by
  by_cases small:∃i,Tendsto (fun n=>μ.real (E i n)) atTop (𝓝 0)
  · obtain ⟨i,zero⟩:=small
    exact ⟨0,squeeze_zero (fun _=>measureReal_nonneg)
      (fun n=>measureReal_mono (μ:=μ) (s₂:=E i n) (fun _ a=>a i)) zero⟩
  have represented (i):∃U:WhitePattern,∀n,E i n=U.event n:=
    (known i).resolve_right (fun z=>small ⟨i,z⟩)
  choose U eq using represented
  obtain ⟨z,limit⟩:=pay U
  exact ⟨z,limit.congr (fun n=>by simp only [eq])⟩

structure WhiteApproximant (μ:Measure Config)(F:ℕ→Set Config)(δ:ℝ) where
  k:ℕ
  denominator:0<k
  Slot:Type
  finite:Fintype Slot
  sample:ℕ→Slot→Set Config
  measured:∀n i,MeasurableSet (sample n i)
  eligible:Slot→Prop
  source:∀i,eligible i→PricedOrTiny μ (fun n=>sample n i)
  vote:(Slot→Prop)→Prop
  erase:∀T,vote T↔vote (fun i=>eligible i ∧ T i)
  error:∀ᶠ n:ℕ in atTop,μ.real {ω|¬(ω∈F (k*n)↔vote (fun i=>ω∈sample n i))}≤δ

theorem sparse_white_approximants {I:Type}[Fintype I](μ:Measure Config)[IsFiniteMeasure μ]
    (pay:WhitePatternPrices μ)(F:I→ℕ→Set Config){ε:ℝ}(ep:0<ε)
    (approx:∀i,Nonempty (WhiteApproximant μ (F i) (ε/(Fintype.card I+1:ℝ)))):
    ∃K:ℕ,0<K ∧ ∃g:ℕ→ℝ,∃z:ℝ,Tendsto g atTop (𝓝 z) ∧
       ∀ᶠ n:ℕ in atTop,|μ.real {ω|∀i,ω∈F i (K*n)}-g n|≤ε:=by
  classical
  let A:=fun i=>Classical.choice (approx i)
  let _ (i:I):Fintype (A i).Slot:=(A i).finite
  let E:=fun (i:I) n (j:(A i).Slot)=>(A i).sample n j
  obtain ⟨K,kp,g,z,lim,ok⟩:=genuine_joint_on_multiples μ F (fun i=>(A i).k) (fun i=>(A i).denominator)
    E (fun i=>(A i).measured) (fun i=>(A i).eligible) (fun i=>(A i).vote)
    (fun i=>(A i).erase) (fun s sp G enabled=>by
      let S:=fun p:G=>fun n=>E p.val.1 (s p.val.1*n) p.val.2
      have known (p:G):PricedOrTiny μ (S p):=priced_at_multiple
        ((A p.val.1).source p.val.2 (enabled p.val p.property)) (sp p.val.1)
      obtain ⟨v,hv⟩:=joint_of_priced_or_tiny μ pay S known
      refine ⟨v,hv.congr (fun n=>congrArg μ.real ?_)⟩
      ext ω
      simp [S,GPSPlane.Cutoff.Moment.Corridor.cylinder]) (fun i=>(A i).error)
  refine ⟨K,kp,g,z,lim,?_⟩
  filter_upwards [ok] with n near
  refine near.trans ?_
  have split:0≤ε/(Fintype.card I+1:ℝ):=by positivity
  calc (Fintype.card I:ℝ)*(ε/(Fintype.card I+1:ℝ))≤
        (Fintype.card I+1:ℝ)*(ε/(Fintype.card I+1:ℝ)):=mul_le_mul_of_nonneg_right (by linarith) split
       _=ε:=by field_simp

#print axioms joint_of_priced_or_tiny
#print axioms sparse_white_approximants
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
