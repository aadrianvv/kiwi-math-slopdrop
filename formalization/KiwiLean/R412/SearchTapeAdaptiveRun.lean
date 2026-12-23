import KiwiLean.R412.SearchTapeCorrect
import KiwiLean.R412.SearchTapePhysicalBox
import KiwiLean.R412.SearchTapeOracle
import KiwiLean.R412.SearchTapeFiniteRound
import KiwiLean.R412.SearchOrdinalKernel

/-! Complete operational controller for a printed ordinary indexed LP.
No feasibility or optimization function is an argument: use the actual
Boolean basis scan, exact-value recovery and lexicographic reconstruction.
The only other operations are the separately compiled clock and its exact
signed separating-row reader. Rejected, retrying and terminal rows remain
distinct; after detecting an accepted stage the trajectory is frozen. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {σ τ α β:Type} {m r:ℕ}
theorem restoreCut_read (P:System (Fin r) m) (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (base:HoldsRows P ps) (ok:inputOK ps) (x a:TapeRow m) (xo:x.ok) :
    (restoreCut ps b A x a).1.map TapeRow.point=
      correct (oracle P (ps.map Prod.fst) b) A (target x.point a.point A) (inner m A) x.point ∧
      ∀z∈(restoreCut ps b A x a).1,z.ok := by
  let z:=shiftWords x a (recipSmall (8*A^2)).1
  have E:=shiftWords_spec x a (recipSmall (8*A^2)).1 xo
  have Z:z.1.point=target x.point a.point A:=E.2.trans (by rw [(reciprocals m A).1];rfl)
  let t:=(recipSmall (256*A^2)).1;let d:=(recipSmall (4096*m*A^2)).1
  have F:CorrectFields (oracleWords ps b) (oracle P (ps.map Prod.fst) b) A t d:=
    ⟨fun y h=>oracleWords_read P ps y b base ok h,(reciprocals m A).2.1,(reciprocals m A).2.2,(recipSmall_read _).1.1⟩
  have H:=correctWords_exact F z.1 x E.1 xo (inner m A)
  exact ⟨H.1.trans (by rw [Z]),H.2⟩

theorem probeAdvance_read (P:System (Fin r) m) (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (base:HoldsRows P ps) (ok:inputOK ps) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (see:Point m→τ→Option (Point m)) (decode:σ→τ) (q:ActiveRecord σ m) (s:σ) (xo:q.1.ok)
    (I:(inspect q.1 s).1.map TapeRow.point=see q.1.point (decode s)):
    (probeAdvance ps b A inspect q s).1.map (ActiveRecord.view decode)=
      observedAdvance (oracle P (ps.map Prod.fst) b) see A (q.view decode) (decode s) ∧
      ∀u∈(probeAdvance ps b A inspect q s).1,u.1.ok := by
  cases Q:(inspect q.1 s).1 with
  | none=>
    rw [Q] at I
    simp [probeAdvance,Q,observedAdvance,ActiveRecord.view,←I,xo]
  | some a=>
    rw [Q,Option.map_some] at I
    have H:=restoreCut_read P ps b A base ok q.1 a xo
    have S:see q.1.point (decode s)=some a.point:=I.symm
    cases C:(restoreCut ps b A q.1 a).1 with
    | none=>
      have N:correct (oracle P (ps.map Prod.fst) b) A (target q.1.point a.point A) (inner m A) q.1.point=none:=
        H.1.symm.trans (by rw [C];rfl)
      simp [probeAdvance,observedAdvance,ActiveRecord.view,Q,S,C,N]
    | some z=>
      have N:correct (oracle P (ps.map Prod.fst) b) A (target q.1.point a.point A) (inner m A) q.1.point=some z.point:=
        H.1.symm.trans (by rw [C];rfl)
      have good:=H.2 z (Option.mem_def.mpr C)
      simp [probeAdvance,observedAdvance,ActiveRecord.view,Q,S,C,N,good]


theorem adaptiveTick_view (P:System (Fin r) m) (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (base:HoldsRows P ps) (ok:inputOK ps) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (see:Point m→τ→Option (Point m)) (decode:σ→τ) (run:TapeRow m→α→Guarded σ×ℕ)
    (test:Point m→β→Guarded τ) (coins:α→β) (q:ActiveRecord σ m) (xo:q.1.ok) (j:ℕ) (a:α)
    (R:mapGuard decode (run q.1 a).1=test q.1.point (coins a))
    (I:∀s,(inspect q.1 s).1.map TapeRow.point=see q.1.point (decode s)):
    mapGuard (ActiveRecord.view decode) (adaptiveTick ps b A inspect run q j a).1=
      observedStep (oracle P (ps.map Prod.fst) b) see A test (q.view decode) j (coins a) ∧
      ∀v,(adaptiveTick ps b A inspect run q j a).1=some (some v)→v.1.ok := by
  rcases q with ⟨x,h⟩;cases h with
  | some s=>simp [adaptiveTick,observedStep,ActiveRecord.view,mapGuard,xo]
  | none=>
    change mapGuard decode (run x a).1=test x.point (coins a) at R
    cases z:(run x a).1 with
    | none=>
      have T:test x.point (coins a)=none:=R.symm.trans (by rw [z];rfl)
      simp [adaptiveTick,observedStep,ActiveRecord.view,mapGuard,z,T]
    | some h=>cases h with
      | none=>
        have T:test x.point (coins a)=some none:=R.symm.trans (by rw [z];rfl)
        simp [adaptiveTick,observedStep,ActiveRecord.view,mapGuard,z,T]
      | some s=>
        have T:test x.point (coins a)=some (some (decode s)):=R.symm.trans (by rw [z];rfl)
        let q:ActiveRecord σ m:=(x,none)
        have V:=probeAdvance_read P ps b A base ok inspect see decode q s xo (I s)
        simpa [adaptiveTick,observedStep,ActiveRecord.view,mapGuard,z,T,Option.mem_def,q] using V

#print axioms restoreCut_read
#print axioms adaptiveTick_view
end KiwiLean.R412.BitWork
