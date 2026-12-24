import KiwiLean.R404.Dec24GPSFourBoxWords
import KiwiLean.R404.Dec24NolinRimOrder
import KiwiLean.R404.Dec24NolinStripSource
/-! Exact ordered four-arm source, not a tacit uniformity over
unrelated words. The four paths' landing edges are strictly ordered
even if two uncoloured outer vertices coincide. Nolin's (6.1) can
use a different implicit constant for each fixed cyclic word. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
noncomputable local instance printedWordFintype : Fintype FourWords := Fintype.ofFinite _

def fourOrdered (free:Bool) (k:ℕ) (s:Fin 4→Bool) : Set Config :=
 {ω| ∃ (V:Fin 4→Set Site)(P:∀ i,AxialPath 0 1 k (V i)),
   Pairwise (Disjoint on (fun i=>V i∩axialInterior 0 1 k)) ∧ (free=false → Pairwise (Disjoint on V)) ∧
   StrictMono (fun i=>landingIndex 0 k (P i).last (P i).leave) ∧
   ∃ h:Fin 4,∀i z,z∈V i∩axialInterior 0 1 k→ω z=s (i+h)}

theorem exact_four_order (free:Bool) (k:ℕ) (s:Fin 4→Bool) :
    fourCyclic free k s = fourOrdered free k s := by
  ext ω
  constructor
  · rintro ⟨V,P,dis,ed,ord,word⟩
    refine ⟨V,P,dis,ed,fun i j h=>lt_of_le_of_ne (ord h.le) ?_,word⟩
    exact disjoint_landing_ne (P i) (P j) (dis h.ne)
  · rintro ⟨V,P,dis,ed,ord,word⟩
    exact ⟨V,P,dis,ed,ord.monotone,word⟩

/-- Nolin (arXiv:0711.4948 §6.1, Theorem 26; journal Eq. (6.1)).
Only uniformity below the characteristic length for each *fixed*
cyclic word and the critical-vs-ordinary Bernoulli specialization. -/
def PrintedNolinFour (ε:ℝ):Prop :=
 ∃free:Bool,∀s:FourWords,∃B:ℝ,0≤B ∧ ∀p:Bias,∀k:ℕ,2<k→
   embeddedWindow p (nolinLength ε) k → (siteLaw p).real (fourOrdered free k s.val) ≤
     B*(siteLaw KiwiLean.R398.Arm.critical).real (fourOrdered free k s.val)

theorem printed_four_uniform {ε:ℝ} (src:PrintedNolinFour ε):
 ∃B:ℝ,0≤B ∧ ∃free:Bool,∀p:Bias,∀k:ℕ,2<k→
   embeddedWindow p (nolinLength ε) k →∀s:FourWords,
   (siteLaw p).real (fourCyclic free k s.val) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (fourCyclic free k s.val) := by
  classical
  obtain ⟨free,perWord⟩:=src
  choose B nz bound using perWord
  refine ⟨∑s:FourWords,B s,Finset.sum_nonneg (fun s _=>nz s),free,?_⟩
  intro p k kk below s
  rw [exact_four_order]
  exact (bound s p k kk below).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=B) (fun i _=>nz i) (Finset.mem_univ s)) measureReal_nonneg)
#print axioms printed_four_uniform
end KiwiLean.R404.Triangular.OrdinaryArms
end
