import KiwiLean.R404.Dec25CorridorLatchedLimits
import KiwiLean.R404.Dec25CorridorElbowGatePorts
import KiwiLean.R404.Dec25CorridorElbowPhase

/-! A fixed finite list of active labels works for both children of a
true reflex window, including ports clipped to an original wall. Only
ordinary scalar comparisons with a finite collection of limiting wall
levels enter this geometric assertion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem fixed_gate_catalog {I:Bool→Type*}[∀b,Fintype (I b)]{N:ℕ}
    (R:ℕ→ℝ)(rp:∀n,0<R n)(U:ℕ→Rect)(c:ℕ→Site)(q:Quadrant)
    (P Q:ℕ→Set Site)(base:ℕ→Bool→ℤ)(r h H:ℕ→ℕ)
    (x:ℕ→∀b:Bool,I b→ℤ)(v:∀b:Bool,I b→ℝ)
    (cx:∀b j,Tendsto (fun n=>(x n b j:ℝ)/R n) atTop (𝓝 (v b j)))
    (fr:∀ᶠ n in atTop,ElbowFrame (U n) (c n) q (fun b=>Finset.univ.image (x n b))
       (base n) (r n) (h n) (H n) N (P n) (Q n))
    (fd:∀ᶠ n in atTop,∀b,FixedBy (Finset.univ.image (x n false)) (Finset.univ.image (x n true))
       (elbowRect (U n) (c n) q b).sites)
    (L M:Bool→ℝ×ℝ)(dl:∀b,PortLimit R (fun n=>elbowRect (U n) (c n) q b) (L b) (M b))
    (a V:Bool→ℝ)(s w:ℝ)
    (bb:∀b,Tendsto (fun n=>(base n b:ℝ)/R n) atTop (𝓝 (a b)))
    (rr:Tendsto (fun n=>(r n:ℝ)/R n) atTop (𝓝 s))
    (ww:Tendsto (fun n=>((r n+(h n+1)+2:ℕ):ℝ)/R n) atTop (𝓝 w))
    (sv:∀b,Tendsto (fun n=>(axisCoord b (shiftedCut (c n) q (3*(h n+1))):ℝ)/R n) atTop (𝓝 (V b)))
    (lv:∀b,Tendsto (fun n=>(elbowLevels (c n) q (3*(h n+1)) b:ℝ)/R n) atTop (𝓝 (V b)))
    (regular:∀(i:Bool×Fin N)(child b:Bool),let z:=if b=i.1 then V b else a i.1+(i.2.val:ℝ)*s
      realAxis b (L child)≠z ∧ z≠realAxis b (M child))
    (borders:∀(i:Bool×Fin N)(z:ℝ),z=V (!i.1) ∨ (∃j,z=v (!i.1) j) →
      let y:=a i.1+(i.2.val:ℝ)*s; z≠y-w ∧ y+w≠z):
    let lev:=fun n=>elbowLevels (c n) q (3*(h n+1))
    let T:=fun n b=>Finset.univ.image (x n b)
    ∃A:Bool×Fin N→Prop,(∀ᶠ n in atTop,∀i,crossActive (lev n) (base n) (r n) (r n+(h n+1)+2)
       (elbowExtra (T n) (c n) q (3*(h n+1))) (elbowBaseDomain (U n) (c n) q) i ↔ A i) ∧
       ∀i:Bool×Fin N,A i → ∀b,ReadablePort R
         (fun n=>Rect.box (crossCenter (lev n) (base n) (r n) i) (r n))
         (fun n=>elbowRect (U n) (c n) q b):=by
  let lev:=fun n=>elbowLevels (c n) q (3*(h n+1))
  let T:=fun n b=>Finset.univ.image (x n b)
  let center:=fun (i:Bool×Fin N) n=>crossCenter (lev n) (base n) (r n) i
  let coord:=fun (i:Bool×Fin N) (b:Bool)=>if b=i.1 then V b else a i.1+(i.2.val:ℝ)*s
  have cc(i:Bool×Fin N)(b:Bool): Tendsto (fun n=>(axisCoord b (center i n):ℝ)/R n) atTop (𝓝 (coord i b)):=
    cross_center_scaled R lev base r V a s lv bb rr i b
  have inside(i:Bool×Fin N)(d:Bool):∃p:Prop,∀ᶠ n in atTop,center i n∈(elbowRect (U n) (c n) q d).sites ↔ p:=by
    refine ⟨_,rectangle_center_bit R rp _ _ (a:=(coord i false,coord i true)) (dl d) (cc i false) (cc i true) ?_⟩
    exact ⟨(regular i d false).1,(regular i d false).2,(regular i d true).1,(regular i d true).2⟩
  let levs:=fun n b=>insertLevel (axisCoord b (shiftedCut (c n) q (3*(h n+1)))) (x n b)
  let vals:=fun b=>Option.elim' (V b) (v b)
  have lim(b:Bool)(k:Option (I b)):Tendsto (fun n=>(levs n b k:ℝ)/R n) atTop (𝓝 (vals b k)):=by
    cases k with
    | none=>exact sv b
    | some j=>exact cx b j
  have fixed:=elbow_row_labels (n:=N) R rp (fun n=>elbowBaseDomain (U n) (c n) q) lev base r
    (fun n=>r n+(h n+1)+2) a s w levs vals lim bb rr ww (fun i=>elbow_domain_center (inside i))
    (fun i k=>borders i (vals (!i.1) k) (by cases k with
      | none=>exact Or.inl rfl
      | some j=>exact Or.inr ⟨j,rfl⟩))
  obtain ⟨A,ok⟩:=fixed
  have eq(n:ℕ):(fun b=>Finset.univ.image (levs n b))=elbowExtra (T n) (c n) q (3*(h n+1)):=by
    funext b;exact insertLevel_image _ _
  have ok':∀ᶠ n in atTop,∀i,crossActive (lev n) (base n) (r n) (r n+(h n+1)+2)
      (elbowExtra (T n) (c n) q (3*(h n+1))) (elbowBaseDomain (U n) (c n) q) i ↔ A i:=by
    filter_upwards [ok] with n good
    simpa only [←eq n] using good
  refine ⟨A,ok',?_⟩
  intro i ai b
  exact elbow_gate_readable R U c q P Q T base r h H i b fr (fd.mono fun _ k=>k b)
    (ok'.mono fun _ k=>(k i).mpr ai) rr (center i) (fun _=>rfl) (a:=(coord i false,coord i true))
    (cc i false) (cc i true) (inside i b)

#print axioms fixed_gate_catalog
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

