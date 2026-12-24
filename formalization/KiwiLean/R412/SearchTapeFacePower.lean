import KiwiLean.R412.SearchTapeGrowthFace
import KiwiLean.R412.SearchTapeFaceInterface

/-! A single exponent for every signed-direction query on every row,
monotone in a bound for the seven counts. Neither a valid ruler nor a
winning row is assumed in the corresponding numerical bill. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork.FeeBounds
variable {α:Type} {s:α→ℕ}
theorem growsJoin {a b:α→QueryCap} (X:QueryCap.Grows s a) (Y:QueryCap.Grows s b):
    QueryCap.Grows s (fun i=>(a i).join (b i)):=⟨X.1.add Y.1,X.2.add Y.2⟩
theorem growGap {M:α→ℕ} {a:α→QueryCap} (X:Growth s M) (Y:QueryCap.Grows s a):
    QueryCap.Grows s (fun i=>gapCap (M i) (a i)):=by
  unfold gapCap lamCap
  repeat' first | assumption | apply growsJoin | apply QueryCap.Grows.op | apply QueryCap.Grows.natIn | apply QueryCap.Grows.fixed

theorem growPart {u v x m M w k:α→ℕ} (h0:Growth s u) (h1:Growth s v) (h2:Growth s x) (h3:Growth s m) (h4:Growth s M) (h5:Growth s w) (h6:Growth s k) :
    QueryCap.Grows s (fun i=>partCap (u i) (v i) (x i) (m i) (M i) (w i) (k i)):=by
  let a (i:α):QueryCap:=⟨w i,k i⟩
  have B:QueryCap.Grows s a:=⟨h5,h6⟩
  have G:=growGap h4 B
  have W:=h5.add G.1;have K:=h6.add G.2
  exact ⟨g_faceWidth h0 h1 W,((((g_faceFee h0 h1 h2 h3 W K).add G.2).add h6).add h6).add (Growth.const 5)⟩

theorem uniform_part_cap : ∃K,∀u v x m M w k:ℕ,
    let a:=partCap u v x m M w k;a.width+a.fee≤(u+v+x+m+M+w+k+2)^K:=by
  let size (p:ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×ℕ):=p.1+p.2.1+p.2.2.1+p.2.2.2.1+p.2.2.2.2.1+p.2.2.2.2.2.1+p.2.2.2.2.2.2
  have grow:=growPart (s:=size) (u:=fun p=>p.1) (v:=fun p=>p.2.1) (x:=fun p=>p.2.2.1) (m:=fun p=>p.2.2.2.1) (M:=fun p=>p.2.2.2.2.1) (w:=fun p=>p.2.2.2.2.2.1) (k:=fun p=>p.2.2.2.2.2.2)
    (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega)) (Growth.small (fun _=>by dsimp only [size];omega))
  obtain ⟨D,H⟩:=grow.1.add grow.2
  exact ⟨D,fun u v x m M w k=>H (u,v,x,m,M,w,k)⟩

#print axioms growPart
#print axioms uniform_part_cap
end KiwiLean.R412.BitWork.FeeBounds
