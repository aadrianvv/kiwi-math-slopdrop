import KiwiLean.R412.SearchUnchargedKernel

/-! Metre erasure for an arbitrary gate, before specializing either the
physical graph or the LP type. Quantifying the elapsed supply length also
keeps the transport independent of definitional reduction of the solver. -/
set_option autoImplicit false
set_option maxHeartbeats 60000
namespace KiwiLean.R412.Adaptive.ExactLP
open PrivateGrid
variable {Ω U : Type} {m:ℕ}

def unchargedGate (ok:Bool) (solve:Point m→Point m) (inspect:Point m→U→Option (Point m)) (A:ℕ)
    (test:Point m→Ω→Guarded U) (t:ℕ) (u:Fin t→Ω) : Guarded (Point m×Option U) :=
  if ok then Guarded.fold (observedStep solve inspect A test) (solve (fun _=>0),none) t u else some none

def chargedGate (ok:Bool×ℕ) (K:TrialKernel Ω U m) (test:Point m→Ω→Guarded U)
    (u:Fin (outer m K.A)→Ω) : Guarded (Progress U m) :=
  if ok.1 then (K.attempt test u).map (fun r=>r.map (fun s=>{s with charge:=ok.2+s.charge}))
  else some none

theorem dropChargeMap (z:Guarded (Progress U m)) (n:ℕ) :
    (z.map (fun r=>r.map (fun s=>{s with charge:=n+s.charge}))).map (Option.map observeProgress)=
      z.map (Option.map observeProgress) := by
  cases z with | none=>rfl | some a=>cases a <;>rfl

theorem chargedGate_view (ok:Bool×ℕ) (K:TrialKernel Ω U m) (test:Point m→Ω→Guarded U)
    (u:Fin (outer m K.A)→Ω) :
    (chargedGate ok K test u).map (Option.map observeProgress)=
      unchargedGate ok.1 (fun y=>(K.meter y).1) K.inspect K.A test _ u := by
  rcases ok with ⟨b,n⟩;cases b with
  | false=>rfl
  | true=>exact (dropChargeMap (K.attempt test u) n).trans (observe_attempt K test u)

theorem unchargedGate_congr (p q:Bool) (v w:Point m→Point m) (H:p=q) (E:p=true→v=w)
    (insp:Point m→U→Option (Point m)) (A:ℕ) (test:Point m→Ω→Guarded U) (s:ℕ) (u:Fin s→Ω) :
    unchargedGate p v insp A test s u=unchargedGate q w insp A test s u := by
  subst q;cases p with
  | false=>rfl
  | true=>rw [E rfl]

#print axioms chargedGate_view
#print axioms unchargedGate_congr
end KiwiLean.R412.Adaptive.ExactLP
