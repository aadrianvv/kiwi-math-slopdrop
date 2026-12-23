import KiwiLean.R412.SearchTerminalNoise
import KiwiLean.R412.SearchTerminalChart

/-! Exact channel score from the actual shared dyadic grid and the real
fixed-host chart. The finite index correspondence is a bijection of
physical slots, not a resampling of independent local channels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact
open scoped Classical
variable {n slots l M k : ℕ} {G E : Type} [Fintype G] [DecidableEq G]

theorem terminalNoise_channel (Z : Channels (Fin n) G E) (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Paint (Fin n) l M) (σ : Slots (Fin n) G l M→Fin k)
    (e : E) (index : Fin slots≃Slots (Fin n) G l M)
    (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (x : Fin n) (hd : ∀ i j,CertifiedTape (d i j).1) (hc : ∀ i,CertifiedTape (cap i).1)
    (hb : ∀ i,(base i).1=true ↔ (index i).1=Z.base e)
    (hf : ∀ i y,(fence i y).1=true ↔ paint (index i).2.1 (index i).2.2.1 y ≠ (index i).2.2.2 ∨ y∈Z.forbidden e)
    (hcap : ∀ i,(cap i).1.read=resolution (index i).2.1/(8*M))
    (hdraw : ∀ i,value (draw i).1=(σ (index i)).val)
    (hgrid : value grid.1=k) :
    CertifiedTape (terminalNoise (d x) fence base cap draw grid).1 ∧
    (terminalNoise (d x) fence base cap draw grid).1.read=Z.noise (fun i j=>(d i j).1.read) paint x σ e := by
  obtain ⟨H,R⟩:=terminalNoise_read d fence base cap draw grid x hd hc
  refine ⟨H,R.trans ?_⟩
  unfold Channels.noise
  apply Fintype.sum_equiv index
  intro i
  have E : (Finset.univ.filter fun y=>(fence i y).1=true)=
      (Finset.univ \ Finset.univ.filter (fun y=>paint (index i).2.1 (index i).2.2.1 y=(index i).2.2.2))∪Z.forbidden e := by
    ext y
    simp [hf]
  rw [hdraw,hgrid,hcap,E]
  unfold Channels.multiplier
  by_cases h : (index i).1=Z.base e
  · simp [(hb i).mpr h,h]
  · have no : (base i).1=false := by
      cases h' : (base i).1
      · rfl
      · exact (h ((hb i).mp h')).elim
    simp [no,h]

def terminalScore (initial noise : Fraction×ℕ) (reverse : Bool×ℕ) :=
  addPaid initial (timesPaid (terminalSign reverse) noise)

theorem terminalScore_read (initial noise : Fraction×ℕ) (reverse : Bool×ℕ)
    (hi : CertifiedTape initial.1) :
    CertifiedTape (terminalScore initial noise reverse).1 ∧
    (terminalScore initial noise reverse).1.read=
      initial.1.read+(if reverse.1 then -1 else 1)*noise.1.read := by
  refine ⟨addPaid_cert ..,?_⟩
  rw [terminalScore,addPaid_read hi (timesPaid_cert ..),timesPaid_read,(terminalSign_spec reverse).2]

#print axioms terminalNoise_channel
#print axioms terminalScore_read
end KiwiLean.R412.BitWork
