import KiwiLean.R033.ThreeOrderingLaw
import KiwiLean.R033.PhysicalPolynomialEnvelope
import KiwiLean.R033.ReversePiece
import KiwiLean.R033.FourCharts
/-! Genuine four pathwise Kac tests. The same three coupled streams
are used for every sign and for the printed reciprocal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def refOrdering (F:FBM (1/2))(z:Fin 3→DyadicWorld F)(reverse:Bool):DyadicWorld F:=
  if reverse then z 1 else z 0

def degreeAssembly (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F):ℕ→ℝ:=
  threePiece n (2*(n/4)) (ordinaryPhysicalStream F (z 0)) (ordinaryPhysicalStream F (z 1)) (ordinaryPhysicalStream F (z 2))

def centerOrdering (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F)(reverse:Bool):ℕ→ℝ:=
  if reverse then fun j=>ordinaryPhysicalStream F (z 2) (n-j)
  else ordinaryPhysicalStream F (z 2)

theorem degreeAssembly_law {F:FBM (1/2)}(n:ℕ)(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))):
    MeasurePreserving (fun z:Fin 3→DyadicWorld F=>fun j:Fin (n+1)=>degreeAssembly F n z j.val)
      (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν)):=by
  have E:(fun z:Fin 3→DyadicWorld F=>fun j:Fin (n+1)=>degreeAssembly F n z j.val)=
    wholeEndRead (ordinaryPhysicalStream F) n (2*(n/4)):=by
    funext z j
    by_cases h:j.val<2*(n/4)
    · simp [wholeEndRead,endSite,degreeAssembly,threePiece,h]
    · by_cases g:n-j.val<2*(n/4) <;>simp [wholeEndRead,endSite,degreeAssembly,threePiece,h,g]
  rw [E];exact whole_end_iid W ν (ordinaryPhysicalStream F) raw n _

theorem degreeAssembly_four_envelopes (F:FBM (1/2)) {n:ℕ}(hn:Even n)
    (z:Fin 3→DyadicWorld F)(g:∀u:Fin 3,∀i,fullPrimitiveMatch F (2^i) (z u i))
    (reverse sg:Bool)(t:ℝ):
    let H:=2*(n/4)
    let R:ℝ:=(H:ℝ)+2
    let N:=prefixCover H
    let s:ℝ:=if sg then -1 else 1
    let V:=degreeAssembly F n z
    let L:=refOrdering F z reverse
    let U:=refOrdering F z (!reverse)
    let M:=centerOrdering F n z reverse
    |shiftedKacRead (n+1) (if reverse then fun j=>V (n-j) else V) s t-
       ∑i∈range N,refPiece F L i R sg t|≤
      (∑i∈range N,ownCharge F L i R t)+sqrt 2*middleMark n R M*blockProfile (log R) t+
      (∑i∈range N,oppositeCharge F U i R t):=by
  let L:=z 0
  let U:=z 1
  let M:=ordinaryPhysicalStream F (z 2)
  let H:=2*(n/4)
  have cut:2*H≤n:=by dsimp only [H];omega
  cases reverse with
  | false=>exact physical_polynomial_envelope F hn L U M (g 0) (g 1) sg t
  | true=>
    change |shiftedKacRead (n+1) (fun j=>threePiece n H (ordinaryPhysicalStream F L) (ordinaryPhysicalStream F U) M (n-j)) (if sg then -1 else 1) t-_|≤_
    rw [shifted_stream_reciprocal cut]
    exact physical_polynomial_envelope F hn U L (fun k=>M (n-k)) (g 1) (g 0) sg t

theorem degreeAssembly_passes_all_roots (F:FBM (1/2))(k:ℕ)(z:Fin 3→DyadicWorld F):
    (0<degreeAssembly F (2*k) z (2*k) ∧ ∀x,0<(kac (2*k+1) (degreeAssembly F (2*k) z)).eval x) ↔
      twoSigns (kac (2*k+1) (degreeAssembly F (2*k) z)) ∧
      twoSigns (printedReverse (2*k) (degreeAssembly F (2*k) z)):=four_compact_charts k _
#print axioms degreeAssembly_law
#print axioms degreeAssembly_four_envelopes
end KiwiLean.R033
