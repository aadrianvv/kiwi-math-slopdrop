import KiwiLean.R412.SearchStock
import KiwiLean.R412.SearchForestGrowth

/-! Compile the real update-chain owner words into addressable finite records,
in exactly the same order as the shape stock. Both list formation and list
reads are charged. This holds for every shape, regardless of acceptability. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {X N:Type}

def pegRead [DecidableEq N] (o:X) (a:N) : List (N×X)→X×ℕ
  | [] => (o,1)
  | p::ps => if a=p.1 then (p.2,3) else let t:=pegRead o a ps; (t.1,t.2+3)
theorem pegRead_work [DecidableEq N] (o:X) (a:N) (ps:List (N×X)) : (pegRead o a ps).2≤3*ps.length+1 := by
  induction ps with
  | nil => simp [pegRead]
  | cons p ps ih => by_cases h:a=p.1 <;> simp [pegRead,h] <;> omega
theorem pegRead_on [DecidableEq N] (o:X) (owner:N→X) (ids:List N) (a:N) (ha:a∈ids) :
    (pegRead o a (ids.map fun v=>(v,owner v))).1=owner a := by
  induction ids with
  | nil => simp at ha
  | cons v vs ih =>
    by_cases h:a=v
    · simp [pegRead,h]
    have ht:=ih ((List.mem_cons.mp ha).resolve_left h)
    simp [pegRead,h,ht]

def pegFun [DecidableEq N] (o:X) (ps:List (N×X)) (a:N) := (pegRead o a ps).1
theorem pegFun_update [DecidableEq N] (o:X) (ps:List (N×X)) (a:N) (x:X) :
    pegFun o ((a,x)::ps)=Function.update (pegFun o ps) a x := by
  funext b; by_cases h:b=a
  · subst b; simp [pegFun,pegRead]
  simp [pegFun,pegRead,h]
def emitRow (a:N) (x:X) : List (List (N×X))→List (List (N×X))×ℕ
  | [] => ([],1)
  | p::ps => let t:=emitRow a x ps; (((a,x)::p)::t.1,t.2+3)
theorem emitRow_val (a:N) (x:X) (ps:List (List (N×X))) :
    (emitRow a x ps).1=ps.map (fun p=>(a,x)::p) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [emitRow,List.map_cons,ih]
theorem emitRow_work (a:N) (x:X) (ps:List (List (N×X))) : (emitRow a x ps).2=3*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [emitRow,ih,List.length_cons]; omega
def emitHeads (a:N) (ps:List (List (N×X))) : List X→List (List (N×X))×ℕ
  | [] => ([],1)
  | x::xs =>
    let u:=emitRow a x ps; let t:=emitHeads a ps xs
    (u.1++t.1,u.2+t.2+2*u.1.length+3)
theorem emitHeads_val (a:N) (ps:List (List (N×X))) (xs:List X) :
    (emitHeads a ps xs).1=(xs ×ˢ ps).map (fun q=>(a,q.1)::q.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [emitHeads,emitRow_val,ih,List.product_cons,List.map_append,List.map_map,Function.comp_def]
theorem emitHeads_work (a:N) (ps:List (List (N×X))) (xs:List X) :
    (emitHeads a ps xs).2=xs.length*(5*ps.length+4)+1 := by
  induction xs with
  | nil => simp [emitHeads]
  | cons x xs ih =>
    simp only [emitHeads,emitRow_work,ih,emitRow_val,List.length_map,List.length_cons,Nat.succ_mul]; omega
theorem emitHeads_read [DecidableEq N] (o:X) (a:N) (ps:List (List (N×X))) (xs:List X) :
    (emitHeads a ps xs).1.map (pegFun o)=(xs ×ˢ (ps.map (pegFun o))).map (fun q=>Function.update q.2 a q.1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [emitHeads,emitRow_val,List.map_append,List.product_cons,List.map_map,Function.comp_def,pegFun_update,ih]
def writtenWords (xs:List X) : List N→List (List (N×X))×ℕ
  | [] => ([[]],2)
  | a::ks => let t:=writtenWords xs ks; let u:=emitHeads a t.1 xs; (u.1,t.2+u.2+2)
theorem writtenWords_read [DecidableEq N] (o:X) (xs:List X) (ks:List N) :
    (writtenWords xs ks).1.map (pegFun o)=words o xs ks := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [writtenWords,words,emitHeads_read,ih]
theorem writtenWords_length (xs:List X) (ks:List N) :
    (writtenWords xs ks).1.length=xs.length^ks.length := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [writtenWords,emitHeads_val,List.length_map,List.length_product,ih,List.length_cons,pow_succ']
theorem writtenWords_keys (xs:List X) (ks:List N) (p:List (N×X)) (hp:p∈(writtenWords xs ks).1) :
    p.map Prod.fst=ks := by
  induction ks generalizing p with
  | nil => simpa [writtenWords] using congrArg (List.map Prod.fst) (List.mem_singleton.mp hp)
  | cons a ks ih =>
    change p∈(emitHeads a (writtenWords xs ks).1 xs).1 at hp
    rw [emitHeads_val] at hp
    obtain ⟨⟨x,q⟩,hq,rfl⟩:=List.mem_map.mp hp
    simp only [List.map_cons,ih q (List.mem_product.mp hq).2]
def wordVisit (n:ℕ) : ℕ→ℕ
  | 0 => 2
  | k+1 => wordVisit n k+n*(5*n^k+4)+3
theorem writtenWords_work (xs:List X) (ks:List N) : (writtenWords xs ks).2=wordVisit xs.length ks.length := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [writtenWords,emitHeads_work,writtenWords_length,ih,List.length_cons,wordVisit]; omega
theorem wordVisit_mono (n:ℕ) : Monotone (wordVisit n) :=
  monotone_nat_of_le_succ (fun i=>by rw [wordVisit]; omega)
theorem wordVisit_growth (k:ℕ) : VisitGrowth (id:ℕ→ℕ) (fun n=>wordVisit n k) := by
  induction k with
  | zero => exact VisitGrowth.const 2
  | succ k ih =>
    have hn:=VisitGrowth.self (id:ℕ→ℕ)
    exact (ih.add (hn.mul (((VisitGrowth.const 5).mul (hn.pow k)).add (VisitGrowth.const 4)))).add (VisitGrowth.const 3)
theorem compiled_owner_words (h:ℕ) : ∃K,∀ {X:Type} (b:Shape h) (o:X) (xs:List X),
    let ks:=(Executable.stock h).nodes b
    let a:=writtenWords xs ks
    a.1.map (pegFun o)=words o xs ks ∧ a.2≤(xs.length+2)^K ∧ ∀p∈a.1,p.length=Fintype.card b.Nodes := by
  obtain ⟨K,hK⟩:=wordVisit_growth (4*h)
  refine ⟨K,?_⟩; intro X b o xs
  let ks:=(Executable.stock h).nodes b
  have hk:ks.length=Fintype.card b.Nodes:=(Executable.stock h).pins_len b
  refine ⟨writtenWords_read o xs ks,?_,?_⟩
  · exact (writtenWords_work xs ks).le.trans ((wordVisit_mono xs.length (hk.le.trans b.sizes.1)).trans (hK xs.length))
  intro p hp
  have e:=congrArg List.length (writtenWords_keys xs ks p hp)
  rw [List.length_map,hk] at e; exact e
#print axioms writtenWords_read
#print axioms writtenWords_keys
#print axioms writtenWords_work
#print axioms compiled_owner_words
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

