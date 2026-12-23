import KiwiLean.R412.SearchTapeSignalPrice

/-! Charge the physical report page construction and all future reads.
No nonemptiness or successful LP assumption is used by this cost bound. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
namespace ReportPrice
variable {X E:Type} {N:ℕ}

theorem firstCell_preserves {α β:Type} (eq:α→α→Bool×ℕ) (d:β) (i:α) (l:List (α×β))
    (P:β→Prop) (D:P d) (H:∀p∈l,P p.2) : P (firstCell eq d i l).1 := by
  induction l with
  | nil=>exact D
  | cons p l ih=>
    rw [firstCell];dsimp only;split
    · exact H p List.mem_cons_self
    exact ih (fun q h=>H q (List.mem_cons_of_mem _ h))

theorem written_cells {α β:Type} (f:α→β×ℕ) (l:List α) (P:β→Prop) (F:∀a∈l,P (f a).1) :
    ∀p∈(tabKeys f l).1,P p.2 := by
  intro p hp;rw [tabKeys,gather_rows,List.mem_map] at hp
  obtain ⟨a,ha,rfl⟩:=hp;exact F _ ha

def bankScoreFee (d q k:ℕ):=1+(d*q)*(k+k+6)
def bankLengthFee (d k:ℕ):=1+d*(k+3)
def peakRead (d k w:ℕ):QueryCap:=⟨1+w,extentCap d (1+w) (2+bankLengthFee d k)⟩
def reportFee (d q l M:ℕ) (s b:QueryCap) (right eq:ℕ) :=
  let a:=amp b l M;let p:=peakRead d eq s.width
  let f:=long b ⟨a.width,2⟩ ⟨p.width,2⟩ (lip l M) q
  (1+(d*q)*(s.fee+5))+(1+d*(right+bankScoreFee d q eq+3+5))+p.fee+a.fee+f.fee+
    8*(d*q+d+q+2)^2+9

structure SignalCaps (p:SignalPage X E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (s a l:QueryCap) (fs fl:ℕ):Prop where
  score: ∀e x,(⟨s.width+1,fs⟩:QueryCap).Holds (p.score eqE eqX e x)
  length: ∀e,(⟨s.width+1,fl⟩:QueryCap).Holds (p.length eqE e)
  amplitude: a.Holds p.amplitude
  longer: l.Holds p.long

attribute [local irreducible] longWord amplitudeWord lipschitzWord extreme tabKeys firstCell writeScore

theorem writeSignals_fee (M l:ℕ) (xs:List X) (es:List E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (raw:E→X→QRead) (right:E→X×ℕ) (D delta b:QRead) (part:E→X→Fin (N+1)→Bool→QRead)
    (cr cd cδ cp cb:QueryCap) (kr ke:ℕ) (R:∀e x,cr.Holds (raw e x)) (S:∀e,(right e).2≤kr)
    (dv:cd.Holds D) (de:cδ.Holds delta) (bv:cb.Holds b) (P:∀e x j u,cp.Holds (part e x j u))
    (efee:∀u v,(eqE u v).2≤ke) (V:∀u v,(eqX u v).2≤ke) :
    let sc:=score N M cr cd cδ cp kr
    let am:=amp cb l M
    let lg:=long cb ⟨am.width,2⟩ ⟨(peakRead es.length ke sc.width).width,2⟩ (lip l M) xs.length
    let pp:=writeSignals M l xs es eqE eqX raw right D delta b part
    pp.2≤reportFee es.length xs.length l M sc cb kr ke ∧
    SignalCaps pp.1 eqE eqX sc ⟨am.width,2*am.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (bankScoreFee es.length xs.length ke) (bankLengthFee es.length ke) := by
  intro sc am lg pp
  let q:=xs.length;let d:=es.length;let keys:=es ×ˢ xs
  let scr:=writeScore M raw right D delta part;let sh:=tabKeys scr keys
  have K (a) : sc.Holds (scr a):=writeScore_bound M raw right D delta part cr cd cδ cp kr R S dv de P a
  have kl:keys.length=d*q:=List.length_product es xs
  have sl:sh.1.length=d*q:=by rw [show sh.1.length=keys.length from by
    simpa only [List.length_map] using congrArg List.length (tabKeys_keys scr keys),kl]
  let cmp:=bothKeys eqE eqX
  have C (u v:E×X):(cmp u v).2≤ke+ke+3 :=
    Nat.add_le_add_right (Nat.add_le_add (efee ..) (V ..)) 3
  let rd (e:E) (x:X):=firstCell cmp zeroTape (e,x) sh.1
  let w:=sc.width+1;let hold (x:Fraction):Prop:=x.valid ∧ x.width≤w
  have Z:hold zeroTape:=⟨zeroTape_ok.2.1,zeroTape_ok.2.2 ▸ Nat.le_add_left _ _⟩
  have cell (a):hold (scr a).1:=⟨(K a).1,(K a).2.1.trans (Nat.le_succ _)⟩
  have RV (e x):hold (rd e x).1:=firstCell_preserves cmp zeroTape _ _ hold Z (written_cells scr keys hold (fun a _=>cell a))
  have RK (e x):(rd e x).2≤bankScoreFee d q ke := by
    have H:=firstCell_cost cmp (ke+ke+3) C zeroTape (e,x) sh.1
    rw [sl] at H;exact H
  let len (e:E):QRead:=let u:=right e;let y:=rd e u.1;(y.1,u.2+y.2+3)
  let lh:=tabKeys len es;let get (e:E):=firstCell eqE zeroTape e lh.1
  have ll:lh.1.length=d:=by simpa only [List.length_map] using congrArg List.length (tabKeys_keys len es)
  have LV (e):hold (get e).1:=firstCell_preserves eqE zeroTape _ _ hold Z
    (written_cells len es hold (fun a _=>RV a (right a).1))
  have LK (e):(get e).2≤bankLengthFee d ke:=by have H:=firstCell_cost eqE ke efee zeroTape e lh.1;rw [ll] at H;exact H
  have LC (i):(len i).2≤kr+bankScoreFee d q ke+3:=
    Nat.add_le_add_right (Nat.add_le_add (S i) (RK i (right i).1)) 3
  let peak:=extreme true (fun _=>(zeroTape,2)) get es
  have U:hold peak.1 := extreme_holds true _ get es hold Z (fun e _=>⟨(LV e).1,LV e⟩)
  have wf:w=1+sc.width:=Nat.add_comm .. 
  have PC:=extreme_work true (fun _=>(zeroTape,2)) get es w (2+bankLengthFee d ke) (Nat.le_add_right ..)
    (fun e _=>⟨(LV e).1,(LV e).2,(LK e).trans (Nat.le_add_left ..)⟩)
  rw [wf] at PC
  have U':(⟨(peakRead d ke sc.width).width,2⟩:QueryCap).Holds (peak.1,2):=⟨U.1,U.2.trans_eq wf,le_rfl⟩
  let a:=amplitudeWord b l M
  have aw:am.Holds a:=amp_bound bv l M
  have fa:=long_bound bv (show (⟨am.width,2⟩:QueryCap).Holds (a.1,2) from ⟨aw.1,aw.2.1,le_rfl⟩) U' (lip_bound l M) q
  have shc:=tabKeys_cost scr keys sc.fee (fun a _=>(K a).2.2)
  rw [kl] at shc
  have lhc:=tabKeys_cost len es _ (fun i _=>LC i)
  constructor
  · change sh.2+lh.2+peak.2+a.2+(longWord b (a.1,2) (peak.1,2) (lipschitzWord l M) q).2+
        8*(keys.length+d+q+2)^2+9≤_
    rw [kl]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add shc lhc) PC) aw.2.2) fa.2.2) _) 9
  exact ⟨fun e x=>⟨(RV e x).1,(RV e x).2,RK e x⟩,fun e=>⟨(LV e).1,(LV e).2,LK e⟩,
    ⟨aw.1,aw.2.1,Nat.add_le_add_right (Nat.mul_le_mul_left 2 aw.2.1) 3⟩,
    ⟨fa.1,fa.2.1,Nat.add_le_add_right (Nat.mul_le_mul_left 2 fa.2.1) 3⟩⟩

#print axioms writeSignals_fee
end ReportPrice
end KiwiLean.R412.BitWork
