import KiwiLean.R412.SearchTapeQueryBudget
import KiwiLean.R412.SearchTapeSignalPage

/-! A complete uniform charge for each signed numerical report entry:
two radial words, every selected directional contribution, every level,
and the retained last-site query. There is no unpriced rational step. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
namespace ReportPrice
variable {X E:Type} {N:ℕ}
open QueryCap (literal)

def rad (v r d:QueryCap) := ((literal 0).serial ((v.serial d).serial (literal 10))).serial
  ((literal 0).serial ((r.serial d).serial (literal 20)))
def scaling (delta:QueryCap) (M:ℕ) := ((literal 10).serial ((literal 1000000).serial delta)).serial (QueryCap.nat M)
def pulse (N:ℕ) (p:QueryCap) :=QueryCap.collect (N+1) (p.serial p)
def lip (l M:ℕ):=((QueryCap.nat l).serial (literal 4)).serial (QueryCap.nat M)
def amp (b:QueryCap) (l M:ℕ):=((literal 1000).serial (b.serial b)).serial (lip l M)
def long (b a p h:QueryCap) (nV:ℕ):=((literal 100).serial b).serial ((literal 1).serial
  ((a.serial p).serial (h.serial (QueryCap.nat nV))))
def score (N M:ℕ) (raw D delta part:QueryCap) (right:ℕ) :=
  QueryCap.toll right (((scaling delta M).serial (rad raw raw D)).serial (pulse N part))

theorem radial {a b d:QueryCap} {x y z:QRead} (A:a.Holds x) (B:b.Holds y) (D:d.Holds z):
    (rad a b d).Holds (radialWord x y z) :=
  QueryCap.op (QueryCap.op (QueryCap.lit_read 0) (QueryCap.op (QueryCap.op A D .divide) (QueryCap.lit_read 10) .minus) .max)
    (QueryCap.op (QueryCap.lit_read 0) (QueryCap.op (QueryCap.op B D .divide) (QueryCap.lit_read 20) .minus) .max) .min

theorem scaling_bound {a:QueryCap} {x:QRead} (H:a.Holds x) (M:ℕ): (scaling a M).Holds (ampT x M) :=
  QueryCap.op (QueryCap.op (QueryCap.lit_read 10) (QueryCap.op (QueryCap.lit_read 1000000) H .times) .times)
    (QueryCap.nat_read M) .times

theorem pulse_bound {c:QueryCap} (p:Fin (N+1)→Bool→QRead) (F:∀j u,c.Holds (p j u)) :
    (pulse N c).Holds (pulseWord p) := by
  have E:=QueryCap.sum (List.finRange (N+1)) (fun j=>bookOp .plus (p j false) (p j true))
    (fun j _=>QueryCap.op (F j false) (F j true) .plus)
  rw [List.length_finRange] at E;exact E

theorem lip_bound (l M:ℕ): (lip l M).Holds (lipschitzWord l M) :=
   QueryCap.op (QueryCap.op (QueryCap.nat_read l) (QueryCap.lit_read 4) .plus) (QueryCap.nat_read M) .times
theorem amp_bound {b:QueryCap} {x:QRead} (B:b.Holds x) (l M:ℕ):(amp b l M).Holds (amplitudeWord x l M) :=
   QueryCap.op (QueryCap.op (QueryCap.lit_read 1000) (QueryCap.op B B .times) .times) (lip_bound l M) .times
theorem long_bound {cb ca cp ch:QueryCap} {b a p h:QRead} (B:cb.Holds b) (A:ca.Holds a) (P:cp.Holds p) (L:ch.Holds h) (nV:ℕ):
    (long cb ca cp ch nV).Holds (longWord b a p h nV) :=
   QueryCap.op (QueryCap.op (QueryCap.lit_read 100) B .times)
    (QueryCap.op (QueryCap.lit_read 1) (QueryCap.op (QueryCap.op A P .times)
      (QueryCap.op L (QueryCap.nat_read nV) .times) .plus) .plus) .times

theorem writeScore_bound (M:ℕ) (raw:E→X→QRead) (right:E→X×ℕ) (D delta:QRead)
    (part:E→X→Fin (N+1)→Bool→QRead) (cr cd cδ cp:QueryCap) (kr:ℕ)
    (R:∀e x,cr.Holds (raw e x)) (S:∀e,(right e).2≤kr) (dv:cd.Holds D) (de:cδ.Holds delta)
    (P:∀e x j u,cp.Holds (part e x j u)) (k:E×X) :
    (score N M cr cd cδ cp kr).Holds (writeScore M raw right D delta part k) :=
  QueryCap.extra (QueryCap.op (QueryCap.op (scaling_bound de M) (radial (R _ _) (R _ _) dv) .times)
    (pulse_bound _ (P k.1 k.2)) .plus) (S k.1)

theorem score_growth {α:Type} {size:α→ℕ} {n m q:α→ℕ} {a d e p:α→QueryCap}
    (N:Growth size n) (M:Growth size m) (Q:Growth size q)
    (A:QueryCap.Grows size a) (D:QueryCap.Grows size d) (E:QueryCap.Grows size e) (P:QueryCap.Grows size p) :
    QueryCap.Grows size (fun i=>score (n i) (m i) (a i) (d i) (e i) (p i) (q i)) :=by
  let c:=fun t:ℕ=>@QueryCap.Grows.fixed α size (literal t)
  let core:=fun t:ℕ=>(c 0).op ((A.op D).op (c t))
  let r:QueryCap.Grows size (fun i=>rad (a i) (a i) (d i)):=(core 10).op (core 20)
  let s:QueryCap.Grows size (fun i=>scaling (e i) (m i)):=((c 10).op ((c 1000000).op E)).op (QueryCap.Grows.natIn M)
  let p':QueryCap.Grows size (fun i=>pulse (n i) (p i)):=QueryCap.Grows.collect N.succ (P.op P)
  exact QueryCap.Grows.toll Q ((s.op r).op p')

#print axioms writeScore_bound
#print axioms score_growth
end ReportPrice
end KiwiLean.R412.BitWork
