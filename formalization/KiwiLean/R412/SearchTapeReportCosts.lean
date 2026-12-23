import KiwiLean.R412.SearchTapeReportDevice

/-! No final table size is guessed from a successful verifier outcome.
Build and charge the actual saved metric/score records, including the
common-direction minimum, and bound subsequent repeated reads. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation.Exact Adaptive
open Routing.Diagram.Search.BoardMeter
variable {X I E L A:Type} {m M N l:ℕ} {n:E→ℕ}

def dirCap (raw D part:QueryCap) (right:ℕ):QueryCap:=
  let rad:=QueryCap.toll right (ReportPrice.rad raw raw D)
  (⟨3*rad.width+2,absGapFee rad.width rad.fee⟩:QueryCap).join part

theorem ReportDevice.dir_caps (p:ReportDevice X I E L N m n) (M:ℕ) (v:TapeRow m)
    (raw D part:QueryCap) (right:ℕ) (R:∀e x,raw.Holds (p.raw e x)) (Z:D.Holds p.D) (S:∀e,(p.right e).2≤right)
    (P:∀j e x y,part.Holds (p.face.paidMetric p.rank M v j e x y)) (i:Option (Fin (N+1))) (e:E) (x y:X):
    (dirCap raw D part right).Holds (p.directionsAt M v i e x y):=by
  let r:=QueryCap.toll right (ReportPrice.rad raw raw D)
  have A (a:E) (u:X):r.Holds (p.radAt a u):=QueryCap.extra (ReportPrice.radial (R a u) (R a (p.right a).1) Z) (S a)
  cases i with
  | none=>
    have H:=absoluteGap_fee (p.radAt e x) (p.radAt e y) r.width r.fee (A e x).2 (A e y).2
    exact ⟨(absoluteGap_spec _ _ (A e x).1 (A e y).1).1,H.1.trans (Nat.le_add_right ..),H.2.trans (Nat.le_add_right ..)⟩
  | some i=>exact ⟨(P i e x y).1,(P i e x y).2.1.trans (Nat.le_add_left ..),(P i e x y).2.2.trans (Nat.le_add_left ..)⟩

def jointCap (N key shelf price:ℕ) (d b old:QueryCap):QueryCap:=
  let w:=d.width+b.width+old.width;let c:=d.fee+b.fee+old.fee
  ⟨boardWidth shelf w,emitDirectionFee N key+jointBill (N+2) shelf price w c+3⟩

theorem ReportDevice.joint_caps (p:ReportDevice X I E L N m n) (M:ℕ) (v:TapeRow m) (t:TapeStage X M)
    (dirs b old:QueryCap) (s k:ℕ) (F:Fits p.table s k) (B:b.Holds p.face.bound)
    (D:∀i e x y,dirs.Holds (p.directionsAt M v i e x y)) (O:∀x y,old.Holds (pageRead p.eq t.costs x y))
    (x y:X): (jointCap N p.key s k dirs b old).Holds (p.lastDistance M v t x y):=by
  let w:=dirs.width+b.width+old.width;let c:=dirs.fee+b.fee+old.fee
  exact terminalHot_fee p.table (p.directionsAt M v) p.face.bound (pageRead p.eq t.costs) s k p.key w c F x y
    (fun i e a z=>⟨(D i e a z).1,(D i e a z).2.1.trans (by dsimp only [w];omega),(D i e a z).2.2.trans (by dsimp only [c];omega)⟩)
    (B.2.1.trans (by dsimp only [w];omega)) (B.2.2.trans (by dsimp only [c];omega))
    ⟨(O x y).1,(O x y).2.1.trans (by dsimp only [w];omega),(O x y).2.2.trans (by dsimp only [c];omega)⟩

def metricWriteFee (n:ℕ) (j:QueryCap):=(1+n^2*(j.fee+invBill j.width+8))+3*(n+1)^2+3
def postBill (n d N M l:ℕ) (joint raw denom delta part b:QueryCap) (right eq:ℕ):=
  metricWriteFee n joint+ReportPrice.reportFee d n l M (ReportPrice.score N M raw denom delta part right) b right eq+4

theorem ReportDevice.report_caps (p:ReportDevice X I E L N m n) (M l:ℕ) (v:TapeRow m) (stage:TapeStage X M)
    (joint raw denom delta part b:QueryCap) (right eq:ℕ) (J:∀x y,joint.Holds (p.lastDistance M v stage x y))
    (D:denom.Holds p.D) (de:delta.Holds p.delta) (B:b.Holds p.face.bound) (R:∀e x,raw.Holds (p.raw e x))
    (P:∀e x j u,part.Holds (p.face.paidPart p.rank M v j e u x)) (S:∀e,(p.right e).2≤right)
    (all:∀x,x∈p.xs) (xe:∀x y,(p.eq x y).1=true↔x=y) (XC:∀x y,(p.eq x y).2≤eq) (EC:∀a z,(p.edge a z).2≤eq):
    let q:=p.reportSheet M l v stage;let sc:=ReportPrice.score N M raw denom delta part right
    let amp:=ReportPrice.amp b l M
    let lg:=ReportPrice.long b ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead p.es.length eq sc.width).width,2⟩ (ReportPrice.lip l M) p.xs.length
    q.2≤postBill p.xs.length p.es.length N M l joint raw denom delta part b right eq ∧
    (∀x y,(⟨joint.width+1,oldLookup p.xs.length eq⟩:QueryCap).Holds (q.1.distance p.eq x y)) ∧
    ReportPrice.SignalCaps q.1.signal p.edge p.eq sc ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (ReportPrice.bankScoreFee p.es.length p.xs.length eq) (ReportPrice.bankLengthFee p.es.length eq):=by
  intro q sc amp lg
  let d:=p.lastDistance M v stage;let row:=metricPage p.xs d
  have K:=metricPage_fee p.xs d joint.width joint.fee (fun x y=>(J x y).2)
  have A:=ReportPrice.writeSignals_fee M l p.xs p.es p.edge p.eq p.raw p.right p.D p.delta p.face.bound
    (fun e x j u=>p.face.paidPart p.rank M v j e u x) raw denom delta part b right eq R S D de B P EC XC
  refine ⟨Nat.add_le_add_right (Nat.add_le_add K A.1) 4,?_,A.2⟩
  intro x y
  have rd:(q.1.distance p.eq x y).1=(pack (d x y).1).1:=metricPage_lookup p.xs all p.eq xe d x y
  have L:=pageRead_cost p.eq eq XC row.1 x y
  rw [show row.1.length=p.xs.length*p.xs.length from metricPage_count ..] at L
  exact ⟨rd ▸ (certified_pack _).1,rd ▸ (pack_window _).trans (Nat.add_le_add_right (J x y).2.1 1),L⟩

#print axioms ReportDevice.dir_caps
#print axioms ReportDevice.report_caps
end KiwiLean.R412.BitWork
