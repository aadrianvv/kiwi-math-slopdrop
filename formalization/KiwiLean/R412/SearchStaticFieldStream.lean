import KiwiLean.R412.SearchStaticFieldStock
/-! Bind every physical source candidate to a complete dependent code
payload. The same ordered forest is shared by the LP, metadata and real
headers; rejected entries remain in place. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u v
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n) (con:(sourceGraph n bits L).Connected)
def printFields : List (FieldPage Ω n)×ℕ :=
  let a:=inputStock h n bits L len hn con
  let f:=fieldScripts H put a con hn
  let t:=fieldFlat f a.deck.attach;let time:=a.prep+t.2
  (t.1,time*(time+n+2))
theorem observeFields {A:Type} {B:Type u} {C:Type v} (xs:List A) (f:{a//a∈xs}→List B×ℕ)
    (read:B→C) (g:A→List C) (ok:∀i,(f i).1.map read=g i.val) :
    (fieldFlat f xs.attach).1.map read=xs.flatMap g := by
  simp only [fieldFlat_val,List.map_flatMap,ok]
  calc _ = (xs.attach.map Subtype.val).flatMap g := by rw [List.flatMap_map]
       _ = _ := by rw [List.attach_map_subtype_val]
theorem printFields_fee (pay:ℕ) (Q:∀(b:PriceCase h (fixedNamePower h)) (s:b.z.2.key.Script) (u:HostPass H b.z.2.key),
    (put b s u b.d rfl).2≤(b.n+2)^pay) :
    ∃k,∀(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
      (printFields H put bits L len hn con).2≤(n+2)^k := by
  obtain ⟨D,F⟩:=inputStock_fee h
  let p:=fun n=>scriptCaseFee h (pageCaseFee h pay n)
  let t:=fun n=>(n+2)^D+(1+(n+2)^degree h*(p n+2*scriptBound h+4))
  have C:=candidateFee_growth h;have M:=tableCap_growth h;have W:=widthMeter_work (fixedNamePower h)
  let x:=Growing.source (id:ℕ→ℕ);let hs:=Growing.constant (s:=(id:ℕ→ℕ)) (scriptBound h)
  let v:Growing id:=⟨candidateFee h,C⟩;let tag:Growing id:=⟨tableCap h,M⟩
  let width:Growing id:=⟨fun n=>(widthMeter n (fixedNamePower h)).2,W⟩
  let paid:=v+tag+width+(x+2)^pay+11
  let scripts:Growing id:=(5*hs+1)+(1+hs*(paid+3+4))+3
  have B:VisitGrowth id t:=((x+2)^D+(1+(x+2)^(degree h)*(scripts+2*hs+4))).bound
  obtain ⟨k,K⟩:=B.mul ((B.add (VisitGrowth.self _)).add (VisitGrowth.const 2))
  refine ⟨k,?_⟩;intro n bits L len hn con
  let a:=inputStock h n bits L len hn con;let f:=fieldScripts H put a con hn
  have V:=fieldFlat_work f a.deck.attach (p n) (scriptBound h) (fun c _=>fieldScripts_fee H put a con hn c pay Q)
  rw [List.length_attach] at V
  have V':(fieldFlat f a.deck.attach).2≤1+(n+2)^degree h*(p n+2*scriptBound h+4):=
    V.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ a.length_le) 1)
  have T:a.prep+(fieldFlat f a.deck.attach).2≤t n:=Nat.add_le_add (F n bits L len hn con) V'
  exact (Nat.mul_le_mul T (Nat.add_le_add_right (Nat.add_le_add_right T _) _)).trans (K n)
#print axioms printFields_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

