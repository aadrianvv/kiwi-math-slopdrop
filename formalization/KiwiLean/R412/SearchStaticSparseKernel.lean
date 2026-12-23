import KiwiLean.R412.SearchStaticSparsePorts
import KiwiLean.R412.SearchStaticSparseCap
import KiwiLean.R412.SearchStaticRhsNames
import KiwiLean.R412.SearchStaticRawAdapter

/-! ## SearchStaticPointTemplates -/
/-! Read all old and ordered metric inequalities and each anchor's seven
scalar inequalities. Left/right lists are kept in the original order, not
just up to equality of coefficient multiplicities. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {A X I L E:Type} {m:ℕ} {n:E→ℕ}
def limitsRef (u:A→Ref m) : A⊕A→Emission m
  | .inl x=>small [] [u x] | .inr x=>small [u x] []
theorem limits_val (u:A→Ref m) (l r:ℚ) (x:A⊕A) :
    (limitsRef u x).1=semantic (Tests.between (fun i=>(u i).1) l r x):=by cases x <;> rfl
def metricRef (f:X→X→Ref m) : Tests.MetricIndex X→Emission m
  | .inl q=>limitsRef (fun p:X×X=>f p.1 p.2) q
  | .inr (.inl x)=>small [f x x] []
  | .inr (.inr (.inl p))=>small [f p.1 p.2] [f p.2 p.1]
  | .inr (.inr (.inr p))=>small [f p.1 p.2.2] [f p.1 p.2.1,f p.2.1 p.2.2]
theorem metric_val (f:X→X→Ref m) (i:Tests.MetricIndex X) :
    (metricRef f i).1=semantic (Tests.metric (fun x y=>(f x y).1) i):=by
  rcases i with (_|_)|_|_|_ <;> rfl
def edgeTest (g:X→X→Bool×ℕ) (f:X→X→Ref m) (a:X×X) :=
  guard (g a.1 a.2) fun _=>small [f a.1 a.2] []
theorem edge_val (g:X→X→Bool×ℕ) (f:X→X→Ref m) (q:ℚ) (a:X×X) :
    (edgeTest g f a).1=semantic (RawMatrix.edgeRows (fun x y=>(g x y).1) (fun x y=>(f x y).1) q a) := by
  cases h:(g a.1 a.2).1 <;> simp [edgeTest,guard_val,semantic,RawMatrix.edgeRows,Tests.guard,h,small_val]
def orderRef (p:Ports X I E L n) (e:E) (f:X→X→Ref m) : Tests.OrderIndex X→Emission m
  | .inl a=>metricRef f a
  | .inr (.inl a)=>edgeTest (p.paired e) f a
  | .inr (.inr (.inl a))=>edgeTest (p.tied e) f a
  | .inr (.inr (.inr (.inl a)))=>guard (two (p.ordered e a.1 a.2.1) (p.ordered e a.2.1 a.2.2)) fun _=>
      small [f a.1 a.2.1] [f a.1 a.2.2]
  | .inr (.inr (.inr (.inr a)))=>guard (two (p.ordered e a.1 a.2.1) (p.ordered e a.2.1 a.2.2)) fun _=>
      small [f a.2.1 a.2.2] [f a.1 a.2.2]
theorem guarded_sem (q:Bool×ℕ) (P:Prop) [Decidable P] (E:q.1=true↔P)
    (u:Unit→Emission m) (v:SparseRow m) (H:P→(u ()).1=semantic v) :
    (guard q u).1=semantic (Tests.guard P v) := by
  by_cases b:P
  · have t:=E.mpr b;simp only [guard_val,t,ite_true,Tests.guard,b];exact H b
  · have t:q.1=false:=by cases c:q.1 <;> simp_all
    simp [guard_val,t,Tests.guard,b,semantic]
theorem order_val [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) (H:Truth p T)
    (e:E) (f:X→X→Ref m) (q:ℚ) (a:Tests.OrderIndex X) :
    (orderRef p e f a).1=semantic (T.orderRows e (fun x y=>(f x y).1) q a) := by
  rcases a with a|a|a|a|a
  · exact metric_val f a
  · apply guarded_sem (p.paired e a.1 a.2) _ (by rw [H.paired]);intro;rfl
  · apply guarded_sem (p.tied e a.1 a.2) _ (by rw [H.tied]);intro;rfl
  · apply guarded_sem (two (p.ordered e a.1 a.2.1) (p.ordered e a.2.1 a.2.2)) _ (by simp [two,H.ordered]);intro;rfl
  · apply guarded_sem (two (p.ordered e a.1 a.2.1) (p.ordered e a.2.1 a.2.2)) _ (by simp [two,H.ordered]);intro;rfl
def valueRef (p:Ports X I E L n) (e:E) (f:X→X→Ref m) (a:X) (v:X→Ref m) : Tests.ScalarIndex X→Emission m
  | .inl x=>small [v x] [f a x]
  | .inr (.inl x)=>small [] [v x,f a x]
  | .inr (.inr (.inl x))=>guard (p.ordered e x a) fun _=>small [v x,f a x] []
  | .inr (.inr (.inr (.inl x)))=>guard (p.ordered e a x) fun _=>small [f a x] [v x]
  | .inr (.inr (.inr (.inr (.inl t))))=>small [v t.1] [v t.2,f t.1 t.2,f t.1 t.2]
  | .inr (.inr (.inr (.inr (.inr (.inl t)))))=>guard (p.ordered e t.1 t.2) fun _=>small [v t.1] [v t.2]
  | .inr (.inr (.inr (.inr (.inr (.inr t)))))=>guard (p.paired e t.1 t.2) fun _=>small [v t.1] [v t.2]
theorem value_val [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) (H:Truth p T)
    (e:E) (f:X→X→Ref m) (a:X) (v:X→Ref m) (q:ℚ) (i:Tests.ScalarIndex X) :
    (valueRef p e f a v i).1=semantic (T.scalarRows e (fun x y=>(f x y).1) a (fun x=>(v x).1) q i) := by
  rcases i with i|i|i|i|i|i|i
  · rfl
  · rfl
  · apply guarded_sem (p.ordered e i a) _ (by rw [H.ordered]);intro;rfl
  · apply guarded_sem (p.ordered e a i) _ (by rw [H.ordered]);intro;rfl
  · rfl
  · apply guarded_sem (p.ordered e i.1 i.2) _ (by rw [H.ordered]);intro;rfl
  · apply guarded_sem (p.paired e i.1 i.2) _ (by rw [H.paired]);intro;rfl
#print axioms order_val
#print axioms value_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticLabelTemplates -/
/-! Raw labelled diameter, mass, oscillation and route rows; a variable list
of names is enumerated and each returned address is paid. Route pieces are
not queried on an inactive link. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ} {m:ℕ}
def massRef (p:Ports X I E L n) (f:X→X→Ref m) (x:X) :=
  mappedRight (fun i=>extendRef (p.anchor i) (f x)) p.labels
def diamRef (p:Ports X I E L n) (f:X→X→Ref m) (u:I→Ref m) : Tests.GaugeRows I X→Emission m
  | .inl a=>limitsRef u a
  | .inr (.inl t)=>guard (p.live none t) fun _=>small [f t.2.1 t.2.2] [u t.1]
  | .inr (.inr _)=>mappedLeft u p.labels
def swingRef (p:Ports X I E L n) (e:E) (v:X→Ref m) (u:I→Ref m) : Tests.GaugeRows I X→Emission m
  | .inl a=>limitsRef u a
  | .inr (.inl t)=>guard (p.live (some e) t) fun _=>small [v t.2.1] [v t.2.2,u t.1]
  | .inr (.inr _)=>mappedLeft u p.labels
def linkRef (p:Ports X I E L n) (f:X→X→Ref m) (a:E→X→X→Ref m) (t:X×X×Option L) :=
  guard (p.route t.1 t.2.1 t.2.2) fun _=>
    let v:=p.pieces t.1 t.2.1 t.2.2
    refee (pairOut (refs id [f t.1 t.2.1]) (refs (fun z:E×X×X=>a z.1 z.2.1 z.2.2) v.1)) v.2
variable [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) (H:Truth p T)
include H
theorem mass_val (f:X→X→Ref m) (b:ℚ) (x:X) :
    (massRef p f x).1=semantic (T.measures (fun x y=>(f x y).1) b x) := by
  simp only [massRef,mappedRight_val,extendRef,H.anchor,H.labels];rfl
theorem diam_val (f:X→X→Ref m) (u:I→Ref m) (b:ℚ) (a:Tests.GaugeRows I X) :
    (diamRef p f u a).1=semantic (T.diameter (fun x y=>(f x y).1) (fun i=>(u i).1) b a) := by
  rcases a with (a|a)|a|a
  · rfl
  · rfl
  · apply guarded_sem (p.live none a) _ (by rw [H.live]);intro;rfl
  · simp only [diamRef,mappedLeft_val,H.labels];rfl
theorem swing_val (e:E) (f:X→Ref m) (u:I→Ref m) (a:Tests.GaugeRows I X) :
    (swingRef p e f u a).1=semantic (T.swing e (fun x=>(f x).1) (fun i=>(u i).1) a) := by
  rcases a with (a|a)|a|a
  · rfl
  · rfl
  · apply guarded_sem (p.live (some e) a) _ (by rw [H.swing]);intro;rfl
  · simp only [swingRef,mappedLeft_val,H.labels];rfl
theorem link_val (f:X→X→Ref m) (a:E→X→X→Ref m) (t:X×X×Option L) :
    (linkRef p f a t).1=semantic (T.linkRows (fun x y=>(f x y).1) (fun e x y=>(a e x y).1) t) := by
  apply guarded_sem (p.route t.1 t.2.1 t.2.2) _ (by rw [H.route])
  intro ok
  simp only [refee,pairOut,refs_val,H.pieces _ _ _ ok,partsList,List.map_map,List.map_cons,List.map_nil,semantic,RawMatrix.visit]
  rfl
#print axioms mass_val
#print axioms diam_val
#print axioms swing_val
#print axioms link_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticSparseRunner -/
/-! Read every template of the real LP, directly producing both ordered
address-occurrence lists. Filters use actual typed observations and all
address creation goes through the supplied physical lookup. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
abbrev Addr (X I:Type) {E:Type} (n:E→ℕ) (N m:ℕ) := RawMatrix.Columns X I n N→Ref m
def currentRef (p:Ports X I E L n) (a:Addr X I n N m) (j:Fin (N+1)) : Tests.LevelRows I X→Emission m
  | .inl r=>metricRef (baseRef a j) r
  | .inr (.inl r)=>edgeTest p.graph (baseRef a j) r
  | .inr (.inr (.inl r))=>massRef p (baseRef a j) r
  | .inr (.inr (.inr r))=>diamRef p (baseRef a j) (keyRef a j none) r
def pastRef (p:Ports X I E L n) (a:Addr X I n N m) (v:Fin (N+1)×Fin (N+1)×X) (row:Tests.EarlierRows I X) :=
  guard (decide (v.2.1<v.1),2*N+6) fun _=>
    let f:=extraRef a v.1 v.2.1 v.2.2
    match row with
    | .inl r=>metricRef f r
    | .inr (.inl r)=>small [f r.1 r.2] [baseRef a v.1 r.1 r.2]
    | .inr (.inr r)=>diamRef p f (keyRef a v.1 (some v.2)) r
def axisRef (p:Ports X I E L n) (a:Addr X I n N m) (j:Fin (N+1)) (e:E) : RulerRows X I (n e)→Emission m
  | .inl r=>orderRef p e (edgeRef a j e) r
  | .inr (i,.inl r)=>let v:=p.site e i;refee (valueRef p e (edgeRef a j e) v.1 (scalarRef a j e i) r) v.2
  | .inr (i,.inr r)=>swingRef p e (scalarRef a j e i) (oscRef a j e i) r
def gather (p:Ports X I E L n) (a:Addr X I n N m) : RawMatrix.Rows X I L n N m→Emission m
  | .inl (.inl r)=>limitsRef bare r
  | .inl (.inr (.inl (j,r)))=>currentRef p a j r
  | .inl (.inr (.inr (v,r)))=>pastRef p a v r
  | .inr (j,.inl ⟨e,r⟩)=>axisRef p a j e r
  | .inr (j,.inr r)=>linkRef p (baseRef a j) (edgeRef a j) r
variable [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) (H:Truth p T)
variable (a:Addr X I n N m) (J:RawMatrix.Columns X I n N ↪ Fin m) (hit:∀c,(a c).1=J c)
include hit
omit [DecidableEq X] [DecidableEq I] in
private theorem base_at (j:Fin (N+1)) (x y:X) :
    (baseRef a j x y).1=(Pack.coor (RawMatrix.first J)).base j x y := by
  rw [baseRef,hit]
  simp only [Pack.coor,coreCoordinates,min_eq_left (Nat.le_of_lt_succ j.isLt)];rfl
omit [DecidableEq X] [DecidableEq I] in
private theorem extra_at (j i:Fin (N+1)) (z x y:X) :
    (extraRef a j i z x y).1=(Pack.coor (RawMatrix.first J)).extra j i z x y := by
  rw [extraRef,hit]
  simp only [Pack.coor,coreCoordinates,min_eq_left (Nat.le_of_lt_succ j.isLt),min_eq_left (Nat.le_of_lt_succ i.isLt)];rfl
omit [DecidableEq X] [DecidableEq I] in
private theorem slot_at (j:Fin (N+1)) (z:Option (Fin (N+1)×X)) (i:I) :
    (keyRef a j z i).1=Pack.slots (RawMatrix.first J) j z i := hit _
omit [DecidableEq X] [DecidableEq I] in
private theorem axis_at (j:Fin (N+1)) (e:E) (x y:X) :
    (edgeRef a j e x y).1=Ruler.dis (RawMatrix.axes J j e) x y := hit _
omit [DecidableEq X] [DecidableEq I] in
private theorem scalar_at (j:Fin (N+1)) (e:E) (i:Fin (n e+1)) (x:X) :
    (scalarRef a j e i x).1=Ruler.val (RawMatrix.axes J j e) i x := hit _
omit [DecidableEq X] [DecidableEq I] in
private theorem osc_at (j:Fin (N+1)) (e:E) (i:Fin (n e+1)) (z:I) :
    (oscRef a j e i z).1=Ruler.osc (RawMatrix.axes J j e) i z := hit _
include H
private theorem current_actual (j:Fin (N+1)) (r:Tests.LevelRows I X) :
    (currentRef p a j r).1=semantic (T.current (Pack.coor (RawMatrix.first J)) (Pack.slots (RawMatrix.first J)) j r) := by
  rcases r with r|r|r|r
  · have u:=metric_val (baseRef a j) r;rw [show (fun x y=>(baseRef a j x y).1)=_ from funext (fun x=>funext (base_at a J hit j x))] at u;exact u
  · have u:=edge_val p.graph (baseRef a j) (T.scale j) r
    simp only [base_at a J hit,H.graph] at u;exact u
  · have u:=mass_val p T H (baseRef a j) (10*T.K*T.scale j) r
    simp only [base_at a J hit] at u;exact u
  · have u:=diam_val p T H (baseRef a j) (keyRef a j none) (4*T.K*T.scale 0/T.scale j) r
    simp only [base_at a J hit,slot_at a J hit] at u;exact u
private theorem past_actual (v:Fin (N+1)×Fin (N+1)×X) (r:Tests.EarlierRows I X) :
    (pastRef p a v r).1=semantic (T.earlier (Pack.coor (RawMatrix.first J)) (Pack.slots (RawMatrix.first J)) v r) := by
  apply guarded_sem (decide (v.2.1<v.1),2*N+6) _ decide_eq_true_iff
  intro _;rcases r with r|r|r
  · have u:=metric_val (extraRef a v.1 v.2.1 v.2.2) r
    simp only [extra_at a J hit] at u;exact u
  · change (small [extraRef a v.1 v.2.1 v.2.2 r.1 r.2] [baseRef a v.1 r.1 r.2]).1=_
    rw [small_val];simp only [List.map_cons,List.map_nil,extra_at a J hit,base_at a J hit];rfl
  · have u:=diam_val p T H (extraRef a v.1 v.2.1 v.2.2) (keyRef a v.1 (some v.2)) (4*T.K*T.scale v.2.1/T.scale v.1) r
    simp only [extra_at a J hit,slot_at a J hit] at u;exact u
private theorem axis_actual (j:Fin (N+1)) (e:E) (r:RulerRows X I (n e)) :
    (axisRef p a j e r).1=semantic (T.rulerRows e (RawMatrix.axes J j e) (T.scale j) r) := by
  rcases r with r|⟨i,r|r⟩
  · have u:=order_val p T H e (edgeRef a j e) (T.scale j) r
    simp only [axis_at a J hit] at u;exact u
  · have u:=value_val p T H e (edgeRef a j e) (p.site e i).1 (scalarRef a j e i) (T.scale j) r
    simp only [axis_at a J hit,scalar_at a J hit,H.site] at u
    change (valueRef p e (edgeRef a j e) (p.site e i).1 (scalarRef a j e i) r).1=_
    rw [H.site];exact u
  · have u:=swing_val p T H e (scalarRef a j e i) (oscRef a j e i) r
    simp only [scalar_at a J hit,osc_at a J hit] at u;exact u
theorem gather_actual (r:RawMatrix.Rows X I L n N m) : (gather p a r).1=semantic (T.tests J r) := by
  rcases r with (r|⟨j,r⟩|⟨v,r⟩)|⟨j,⟨e,r⟩|r⟩
  · cases r <;> rfl
  · exact current_actual p T H a J hit j r
  · exact past_actual p T H a J hit v r
  · exact axis_actual p T H a J hit j e r
  · have u:=link_val p T H (baseRef a j) (edgeRef a j) r
    simp only [base_at a J hit,axis_at a J hit] at u;exact u
#print axioms gather_actual
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticSparseFees -/
/-! Count all physical term/guard/coordinate observations, including
variable active-label and route-piece lists and repeated addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {A X I E L:Type} {n:E→ℕ} {m N:ℕ}
theorem limits_fee (u:A→Ref m) (w:ℕ) (H:∀a,(u a).2≤w) (i:A⊕A) :
    (limitsRef u i).2≤smallTicks m w := by
  cases i <;> apply small_work _ _ w (by simp) (by simp) <;> simp [H]
theorem metric_fee (f:X→X→Ref m) (w:ℕ) (H:∀x y,(f x y).2≤w) (i:Tests.MetricIndex X) :
    (metricRef f i).2≤smallTicks m w := by
  rcases i with (_|_)|_|_|_ <;> apply small_work _ _ w (by simp) (by simp) <;> simp [H]
def cellFee (m w:ℕ) := smallTicks m w+batchTicks m w+3*w+24
theorem edge_fee (g:X→X→Bool×ℕ) (f:X→X→Ref m) (w:ℕ) (G:∀x y,(g x y).2≤w) (F:∀x y,(f x y).2≤w) (a:X×X) :
    (edgeTest g f a).2≤cellFee m w := by
  apply (guard_work _ _ w (smallTicks m w) (G ..) _).trans (by unfold cellFee;omega)
  intro _;apply small_work _ _ w (by simp) (by simp) <;> simp [F]
variable (p:Ports X I E L n) (w:ℕ) (P:Caps p w)
include P
theorem order_fee (e:E) (f:X→X→Ref m) (F:∀x y,(f x y).2≤w) (i:Tests.OrderIndex X) :
    (orderRef p e f i).2≤cellFee m w := by
  rcases i with r|r|r|r|r
  · exact (metric_fee f w F r).trans (by unfold cellFee;omega)
  · exact edge_fee _ _ w (P.paired e) F r
  · exact edge_fee _ _ w (P.tied e) F r
  all_goals
    have H:(two (p.ordered e r.1 r.2.1) (p.ordered e r.2.1 r.2.2)).2≤2*w+3:=by have A:=P.ordered e r.1 r.2.1;have B:=P.ordered e r.2.1 r.2.2;change _+_+3≤_;omega
    apply (guard_work _ _ (2*w+3) (smallTicks m w) H _).trans (by unfold cellFee;omega)
    intro _;apply small_work _ _ w (by simp) (by simp) <;> simp [F]
theorem value_fee (e:E) (f:X→X→Ref m) (a:X) (v:X→Ref m) (F:∀x y,(f x y).2≤w) (V:∀x,(v x).2≤w) (i:Tests.ScalarIndex X) :
    (valueRef p e f a v i).2≤cellFee m w := by
  rcases i with i|i|i|i|i|i|i
  all_goals first
    | apply (small_work _ _ w (by simp) (by simp) _ _).trans (by unfold cellFee;omega)
    | apply (guard_work _ _ w (smallTicks m w) (P.ordered ..) _).trans (by unfold cellFee;omega);intro _;apply small_work _ _ w (by simp) (by simp)
    | apply (guard_work _ _ w (smallTicks m w) (P.paired ..) _).trans (by unfold cellFee;omega);intro _;apply small_work _ _ w (by simp) (by simp)
  all_goals simp [F,V]
theorem mass_fee (f:X→X→Ref m) (F:∀x y,(f x y).2≤w) (x:X) : (massRef p f x).2≤cellFee m w := by
  have H (i:I) : (extendRef (p.anchor i) (f x)).2≤2*w+3:=by
    have A:=P.anchor i;have B:=F x (p.anchor i).1;change _+_+3≤_;omega
  exact ((mapped_work _ _ w P.labels (fun a _=>H a)).2).trans (by unfold cellFee;omega)
theorem diam_fee (f:X→X→Ref m) (u:I→Ref m) (F:∀x y,(f x y).2≤w) (U:∀i,(u i).2≤w) (a:Tests.GaugeRows I X) :
    (diamRef p f u a).2≤cellFee m w := by
  rcases a with a|t|_
  · exact (limits_fee u w U a).trans (by unfold cellFee;omega)
  · apply (guard_work _ _ w (smallTicks m w) (P.live none t) _).trans (by unfold cellFee;omega)
    intro _;apply small_work _ _ w (by simp) (by simp) <;> simp [F,U]
  · exact ((mapped_work u _ w P.labels (fun i _=>by have C:=U i;omega)).1).trans (by unfold cellFee;omega)
theorem swing_fee (e:E) (v:X→Ref m) (u:I→Ref m) (F:∀x,(v x).2≤w) (U:∀i,(u i).2≤w) (a:Tests.GaugeRows I X) :
    (swingRef p e v u a).2≤cellFee m w := by
  rcases a with a|t|_
  · exact (limits_fee u w U a).trans (by unfold cellFee;omega)
  · apply (guard_work _ _ w (smallTicks m w) (P.live (some e) t) _).trans (by unfold cellFee;omega)
    intro _;apply small_work _ _ w (by simp) (by simp) <;> simp [F,U]
  · exact ((mapped_work u _ w P.labels (fun i _=>by have C:=U i;omega)).1).trans (by unfold cellFee;omega)
theorem link_fee (f:X→X→Ref m) (g:E→X→X→Ref m) (F:∀x y,(f x y).2≤w) (G:∀e x y,(g e x y).2≤w) (t:X×X×Option L) :
    (linkRef p f g t).2≤2*cellFee m w+w+9 := by
  apply (guard_work _ _ w (2*cellFee m w+5) (P.route t.1 t.2.1 t.2.2) _).trans (by omega)
  intro valid
  let v:=p.pieces t.1 t.2.1 t.2.2;have Q:=P.pieces t.1 t.2.1 t.2.2 valid
  have A:=(refs_work id [f t.1 t.2.1] w (by simp [F]))
  have B:=(refs_work (fun z:E×X×X=>g z.1 z.2.1 z.2.2) v.1 w (fun z _=>G ..)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ Q.1) 1)
  have D:w*(w+m+5)≤w*(2*w+3+m+5):=Nat.mul_le_mul_left _ (by omega)
  change (refs id [f t.1 t.2.1]).2+(refs (fun z:E×X×X=>g z.1 z.2.1 z.2.2) v.1).2+4+v.2+3≤2*cellFee m w+5
  simp only [List.length_cons,List.length_nil,zero_add,one_mul] at A
  change v.1.length≤w ∧ v.2≤w at Q;unfold cellFee smallTicks batchTicks;omega
#print axioms mass_fee
#print axioms link_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticGatherBill -/
/-! An all-row lexicographic-independent bound for producing the two
physical address tapes. There is no assumption on a tape or winner. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
variable (p:Ports X I E L n) (w:ℕ) (P:Caps p w) (a:Addr X I n N m) (A:∀i,(a i).2≤w)
include P A
private theorem current_fee (j:Fin (N+1)) (r:Tests.LevelRows I X) : (currentRef p a j r).2≤cellFee m w := by
  rcases r with r|r|r|r
  · exact (metric_fee _ w (fun x y=>A _) r).trans (by unfold cellFee;omega)
  · exact edge_fee _ _ w P.graph (fun x y=>A _) r
  · exact mass_fee p w P _ (fun x y=>A _) r
  · exact diam_fee p w P _ _ (fun x y=>A _) (fun i=>A _) r
private theorem past_fee (v:Fin (N+1)×Fin (N+1)×X) (r:Tests.EarlierRows I X) :
    (pastRef p a v r).2≤2*N+6+cellFee m w+3 := by
  apply guard_work _ _ (2*N+6) (cellFee m w) le_rfl;intro _
  rcases r with r|r|r
  · exact (metric_fee _ w (fun x y=>A _) r).trans (by unfold cellFee;omega)
  · apply (small_work _ _ w (by simp) (by simp) _ _).trans (by unfold cellFee;omega)
    all_goals simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq];apply A
  · exact diam_fee p w P _ _ (fun x y=>A _) (fun i=>A _) r
private theorem axis_fee (j:Fin (N+1)) (e:E) (r:RulerRows X I (n e)) :
    (axisRef p a j e r).2≤cellFee m w+w+3 := by
  rcases r with r|⟨t,r|r⟩
  · exact (order_fee p w P e _ (fun x y=>A _) r).trans (by omega)
  · exact Nat.add_le_add_right (Nat.add_le_add (value_fee p w P e _ (p.site e t).1 _ (fun x y=>A _) (fun x=>A _) r) (P.site e t)) 3
  · exact (swing_fee p w P e _ _ (fun x=>A _) (fun i=>A _) r).trans (by omega)
def gatherBill (m N w:ℕ) := 2*cellFee m w+2*N+3*w+30
theorem gather_fee (B:m+3≤w) (r:RawMatrix.Rows X I L n N m) :
    (gather p a r).2≤gatherBill m N w := by
  rcases r with (r|⟨j,r⟩|⟨v,r⟩)|⟨j,⟨e,r⟩|r⟩
  · exact (limits_fee (bare (m:=m)) w (fun _=>B) r).trans (by unfold gatherBill cellFee;omega)
  · exact (current_fee p w P a A j r).trans (by unfold gatherBill;omega)
  · exact (past_fee p w P a A v r).trans (by unfold gatherBill;omega)
  · exact (axis_fee p w P a A j e r).trans (by unfold gatherBill;omega)
  · exact (link_fee p w P _ _ (fun x y=>A _) (fun e x y=>A _) r).trans (by unfold gatherBill;omega)
omit A in
theorem gather_lengths [DecidableEq X] [DecidableEq I] (T:RawMatrix X I L E n) (H:Truth p T)
    (J:RawMatrix.Columns X I n N ↪ Fin m) (hit:∀c,(a c).1=J c) (W:3≤w) (r:RawMatrix.Rows X I L n N m) :
    (gather p a r).1.1.length≤w ∧ (gather p a r).1.2.length≤w := by
  rw [gather_actual p T H a J hit]
  apply all_sparse_sizes T J W (H.labels ▸ P.labels) _ r
  intro x y l good
  have E:=(P.pieces x y l ((H.route x y l).trans good)).1
  rw [H.pieces x y l good] at E
  simpa only [partsList,List.length_map,List.length_finRange] using E
#print axioms gather_fee
#print axioms gather_lengths
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticGuardedRhs -/
/-! Read the RHS recipe directly from a printed row name and the one
physical edge/rail query needed for that branch. No tests or rational
numbers are recomputed by reflection. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
def conditionalInv (j:ℕ) (u:Bool×ℕ) : RHS×ℕ:=(if u.1 then .inv j else .zero,u.2+4)
def levelCode (g:X→X→Bool×ℕ) (j:ℕ) : Tests.LevelRows I X→RHS×ℕ
  | .inl a=>(metricName a,5) | .inr (.inl p)=>conditionalInv j (g p.1 p.2)
  | .inr (.inr (.inl _))=>(.mass j,5) | .inr (.inr (.inr a))=>(gaugeName .one (.diam 0 j) a,7)
def orderCode (f:X→X→Bool×ℕ) (j:ℕ) : Tests.OrderIndex X→RHS×ℕ
  | .inl a=>(metricName a,5) | .inr (.inl p)=>conditionalInv j (f p.1 p.2) | _=>(.zero,6)
def valCode (f:X→X→Bool×ℕ) (j:ℕ) : Tests.ScalarIndex X→RHS×ℕ
  | .inr (.inr (.inr (.inr (.inr (.inr p)))))=>conditionalInv j (f p.1 p.2)
  | _=>(.zero,10)
def axisCode (f:X→X→Bool×ℕ) (j:ℕ) {k:ℕ} : RulerRows X I k→RHS×ℕ
  | .inl a=>orderCode f j a | .inr (_, .inl a)=>valCode f j a | .inr (_, .inr a)=>(gaugeName .two .swing a,9)
def rhsCode (p:Ports X I E L n) : RawMatrix.Rows X I L n N m→RHS×ℕ
  | .inl (.inl _)=>(.two,3)
  | .inl (.inr (.inl (j,a)))=>levelCode p.graph j a
  | .inl (.inr (.inr (v,a)))=>(if v.2.1<v.1 then pastName v.2.1 v.1 a else .zero,2*N+12)
  | .inr (j,.inl ⟨e,a⟩)=>axisCode (p.paired e) j a
  | .inr (_,.inr _)=>(.zero,3)
private theorem level_code (g:X→X→Bool×ℕ) (j:ℕ) (a:Tests.LevelRows I X) :
    (levelCode g j a).1=levelName (fun x y=>(g x y).1) j a := by rcases a with a|a|a|a <;> rfl
private theorem axis_code (g:X→X→Bool×ℕ) (j:ℕ) {k:ℕ} (a:RulerRows X I k) :
    (axisCode g j a).1=axisName (fun x y=>(g x y).1) j a := by
  rcases a with (a|a|a|a|a)|⟨t,(a|a|a|a|a|a|a)|a⟩ <;> rfl
theorem rhsCode_val [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) (H:Truth p T)
    (r:RawMatrix.Rows X I L n N m) : (rhsCode p r).1=rhsName T.graph T.paired r := by
  rcases r with (r|⟨j,r⟩|⟨v,r⟩)|⟨j,⟨e,r⟩|r⟩
  · rfl
  · simp only [rhsCode,level_code,H.graph];rfl
  · rfl
  · simp only [rhsCode,axis_code,H.paired];rfl
  · rfl
theorem rhsCode_fee (p:Ports X I E L n) (w:ℕ) (P:Caps p w) (r:RawMatrix.Rows X I L n N m) :
    (rhsCode p r).2≤2*N+w+20 := by
  rcases r with (r|⟨j,r|r|r|r⟩|⟨v,r⟩)|⟨j,⟨e,(r|r|r|r|r)|⟨t,(r|r|r|r|r|r|r)|r⟩⟩|r⟩
  all_goals first | change (p.graph _ _).2+4≤_;have A:=P.graph r.1 r.2;omega
                  | change (p.paired e _ _).2+4≤_;have A:=P.paired e r.1 r.2;omega
                  | simp only [rhsCode,levelCode,axisCode,orderCode,valCode];omega
#print axioms rhsCode_val
#print axioms rhsCode_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter


/-! ## SearchStaticWireRows -/
/-! Final low-level LP writer. Every old constraint occurrence is executed
on the stored tests; sparse addresses, signed numerical rows and copies
into the optimizer's raw interface are each charged. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive BitWork ForestMeter
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
def wireRow (p:Ports X I E L n) (a:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ) (i:RawMatrix.Rows X I L n N m) :=
  let v:=gather p a i;let s:=rhsCode p i;let z:=emitLine v.1.1 v.1.2 K den len scale s.1
  (z.1,v.2+s.2+z.2+7)
def wireRows (p:Ports X I E L n) (a:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ) (r:List (RawMatrix.Rows X I L n N m)) :=
  wholeList (wireRow p a K den len scale) r
def rawRows (p:Ports X I E L n) (a:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ) (r:List (RawMatrix.Rows X I L n N m)) :=
  let v:=wireRows p a K den len scale r;let z:=intoRaw v.1;(z.1,v.2+z.2+4)
variable [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (a:Addr X I n N m)
    (T:RawMatrix X I L E n) (H:Truth p T) (J:RawMatrix.Columns X I n N ↪ Fin m) (A:∀i,(a i).1=J i)
include H A in
theorem wireRow_read (K den len:Word) (scale:ℕ→Word×ℕ) (hK:(value K:ℚ)=T.K) (hD:value den=T.den)
    (hL:value len=T.labels.length) (hS:∀j,(value (scale j).1:ℚ)=T.scale j) (i:RawMatrix.Rows X I L n N m) :
    (wireRow p a K den len scale i).1.decode=
    ((T.compile J).rhs i,(List.finRange m).map (fun j=>(j,(T.compile J).row i j))) := by
  simp only [wireRow,gather_actual p T H a J A,rhsCode_val p T H,semantic]
  rw [emitLine_val,hK,hD,hL,funext hS,←rhs_of_test];rfl
include H A in
theorem rawRows_read (K den len:Word) (scale:ℕ→Word×ℕ) (hK:(value K:ℚ)=T.K) (hD:value den=T.den)
    (hL:value len=T.labels.length) (hS:∀j,(value (scale j).1:ℚ)=T.scale j) (r:List (RawMatrix.Rows X I L n N m)) :
    (rawRows p a K den len scale r).1.map (fun v=>(v.rhs.read,v.cells.map Fraction.read))=
    r.map (fun i=>((T.compile J).rhs i,(List.finRange m).map (fun j=>(T.compile J).row i j))) := by
  simp only [rawRows,intoRaw_val,wireRows,wholeList_val,List.map_map]
  apply List.map_congr_left;intro i _
  let v:=(wireRow p a K den len scale i).1
  have E:=wireRow_read p a T H J A K den len scale hK hD hL hS i
  have F:=congrArg (fun u:ℚ×List (Fin m×ℚ)=>(u.1,u.2.map Prod.snd)) E
  change (v.rhs.fraction.read,(v.coefs.map (fun q=>q.2.fraction)).map Fraction.read)=_
  change (v.rhs.read,(v.coefs.map (fun q=>(q.1,q.2.read))).map Prod.snd)=_ at F
  simpa only [WireQ.fraction_read,List.map_map,Function.comp_def] using F
private theorem line_width (P Q:List (Fin m)) (K den len:Word) (scale:ℕ→Word×ℕ) (tag:RHS) (w:ℕ)
    (hp:P.length≤w) (hq:Q.length≤w) (h4:4≤w) (hK:K.length≤w) (hD:den.length≤w) (hL:len.length≤w) (S:∀j,(scale j).1.length≤w) :
    let l:=(emitLine P Q K den len scale tag).1
    l.coefs.length=m ∧ l.rhs.fraction.width≤1+8*w ∧ ∀a∈l.coefs,a.2.fraction.width≤1+8*w := by
  refine ⟨?_,makeRHS_width K den len scale w h4 hK hD hL S tag,?_⟩
  · simp only [emitLine,mapRecords_val,List.length_map,writeCoeffs,wholeList_val,physicalRange_val,List.length_finRange]
  · simp only [emitLine,mapRecords_val,writeCoeffs,wholeList_val,physicalRange_val,List.map_map]
    intro a ha;obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
    have B:=(columnBits_work P Q w hp hq j).1
    change max (columnBits P Q j).1.word.length 1≤_;omega
def wirePer (m N w:ℕ) := gatherBill m N w+(2*N+w+20)+rowBill m w w w+7
def wholeWireBill (m N w v:ℕ) := (1+v*(wirePer m N w+4))+
    (1+v*(rawLineCost m (1+8*w)+4)+(4*v+1)+3+(4*v+1)+3)+4
include H A in
theorem rawRows_bound (K den len:Word) (scale:ℕ→Word×ℕ) (r:List (RawMatrix.Rows X I L n N m)) (w:ℕ)
    (W:4≤w) (hM:m+3≤w) (P:Caps p w) (F:∀i,(a i).2≤w)
    (hK:K.length≤w) (hD:den.length≤w) (hL:len.length≤w) (S:∀j,(scale j).1.length≤w ∧ (scale j).2≤w) :
    let z:=rawRows p a K den len scale r
    z.2≤wholeWireBill m N w r.length ∧ ∀l∈z.1,l.cells.length≤m ∧ l.Fits (1+8*w) := by
  let emit:=wireRow p a K den len scale;let v:=wireRows p a K den len scale r
  have B (i:RawMatrix.Rows X I L n N m) := gather_lengths p w P a T H J A (by omega:3≤w) i
  have U (i:RawMatrix.Rows X I L n N m) : (emit i).2≤wirePer m N w := by
    have D:=gather_fee p w P a F hM i;have R:=rhsCode_fee p w P i
    have C:=emitLine_work (gather p a i).1.1 (gather p a i).1.2 K den len scale (rhsCode p i).1 w w w (B i).1 (B i).2 W hK hD hL S
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add D R) C) 7
  have cards:v.1.length=r.length:=by simp [v,wireRows,wholeList_val]
  have C: v.2≤1+r.length*(wirePer m N w+4):=wholeList_work emit r _ (fun i _=>U i)
  have f (i:RawMatrix.Rows X I L n N m): (emit i).1.coefs.length≤m ∧ (emit i).1.rhs.fraction.width≤1+8*w ∧ ∀b∈(emit i).1.coefs,b.2.fraction.width≤1+8*w := by
    have L:=line_width (gather p a i).1.1 (gather p a i).1.2 K den len scale (rhsCode p i).1 w (B i).1 (B i).2 W hK hD hL (fun j=>(S j).1)
    exact ⟨L.1.le,L.2⟩
  have F' (u:RawMatrix.Rows X I L n N m×WireLine m) (hu:u∈v.1) :
      u.2.coefs.length≤m ∧ u.2.rhs.fraction.width≤1+8*w ∧ ∀b∈u.2.coefs,b.2.fraction.width≤1+8*w := by
    simp only [v,wireRows,wholeList_val] at hu;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu;exact f i
  have Q:=intoRaw_work v.1 m (1+8*w) F';rw [cards] at Q
  exact ⟨Nat.add_le_add_right (Nat.add_le_add C Q) 4,intoRaw_fits v.1 m (1+8*w) F'⟩
#print axioms rawRows_read
#print axioms rawRows_bound
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter

