import KiwiLean.R412.SearchTapeBatchBank

/-! Every candidate uses a single sequential coin packet. The clock
stream contains all attempted outer calls, levels, colour cells and final
partitions; the second section is terminal paint and the last section is
the shared random-offset grid. No section is sampled on demand. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation Perturbation.Exact Adaptive
variable {X E:Type} {R M N m l w T t:ℕ}

abbrev ClockAddr (X:Type) (R M N T:ℕ):=Fin R×Fin (N+1)×Option (Option (Cell X M))×CoinAddr X M T
abbrev PaintAddr (X:Type) (l M t:ℕ):=Fin (l+4)×CoinAddr X M t

def dealNames (xs:List X) (M:ℕ) : List (Option (Option (Cell X M))) :=
  none::some none::(List.finRange M ×ˢ xs).map (fun p=>some (some p))
def clockNames (xs:List X) (R M N T:ℕ):List (ClockAddr X R M N T):=
  List.finRange R ×ˢ (List.finRange (N+1) ×ˢ (dealNames xs M ×ˢ batchKeys xs M T))
def paintNames (xs:List X) (l M t:ℕ):List (PaintAddr X l M t):=List.finRange (l+4) ×ˢ batchKeys xs M t
def slotNames (xs:List X) (es:List E) (l M:ℕ):List (Slots X E l M):=
  es ×ˢ (List.finRange (l+4) ×ˢ (List.finRange M ×ˢ xs))

theorem dealNames_all (xs:List X) (A:∀x,x∈xs) (i:Option (Option (Cell X M))) : i∈dealNames xs M := by
  rcases i with _|(_|p)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,List.mem_product.mpr ⟨List.mem_finRange _,A _⟩,rfl⟩))
theorem batchNames_all (xs:List X) (A:∀x,x∈xs) (p:CoinAddr X M t) : p∈batchKeys xs M t :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,A _⟩⟩
theorem clockNames_all (xs:List X) (A:∀x,x∈xs) (p:ClockAddr X R M N T) : p∈clockNames xs R M N T :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr
    ⟨dealNames_all xs A _,batchNames_all xs A _⟩⟩⟩
theorem paintNames_all (xs:List X) (A:∀x,x∈xs) (p:PaintAddr X l M t) : p∈paintNames xs l M t :=
  List.mem_product.mpr ⟨List.mem_finRange _,batchNames_all xs A _⟩
theorem slotNames_all (xs:List X) (A:∀x,x∈xs) (es:List E) (B:∀e,e∈es) (p:Slots X E l M) : p∈slotNames xs es l M :=
  List.mem_product.mpr ⟨B _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,A _⟩⟩⟩

def dealStream (u:RawDeal X M T) (p:Option (Option (Cell X M))) :RawBatchTape X M T:=
  match p with | none=>u.2 | some i=>u.1 i
def clockField [Fintype X] (u:RawClock X M N m T)
    (k:ClockAddr X (outer m (cutBound N (Fintype.card X))) M N T):CoinField (M+5):=
  batchLeaves (dealStream (u k.1 k.2.1) k.2.2.1) k.2.2.2
def paintField (u:Fin (l+4)→RawBatchTape X M t) (k:PaintAddr X l M t):CoinField (M+5):=batchLeaves (u k.1) k.2

structure SupplySheet (X E:Type) (R M N l T t:ℕ) where
  clock:List (ClockAddr X R M N T×Word)
  paint:List (PaintAddr X l M t×Word)
  slot:List (Slots X E l M×Word)

def receiveSheet (xs:List X) (es:List E) (R M N l w T t:ℕ) (u:Word): (SupplySheet X E R M N l T t×Word)×ℕ:=
  let cs:=clockNames xs R M N T;let ps:=paintNames xs l M t;let gs:=slotNames xs es l M
  let c:=parseFields (M+5) cs u
  let p:=parseFields (M+5) ps c.1.2
  let g:=parseFields w gs p.1.2
  ((⟨c.1.1,p.1.1,g.1.1⟩,g.1.2),c.2+p.2+g.2+12*(cs.length+ps.length+gs.length+xs.length+es.length+
    R+M+N+l+w+T+t+2)^2+9)

def serializeSupply [Fintype X] (xs:List X) (es:List E) (u:RawSupply X E M N m l w T t):Word:=
  rawSequence (clockField u.1) (clockNames xs _ M N T)++
    (rawSequence (paintField u.2.1) (paintNames xs l M t)++rawSequence u.2.2 (slotNames xs es l M))

theorem receiveSheet_spec [Fintype X] (xs:List X) (es:List E) (u:RawSupply X E M N m l w T t) (tail:Word):
    (receiveSheet xs es (outer m (cutBound N (Fintype.card X))) M N l w T t (serializeSupply xs es u++tail)).1=
      (⟨(clockNames xs _ M N T).map (fun k=>(k,List.ofFn (clockField u.1 k))),
        (paintNames xs l M t).map (fun k=>(k,List.ofFn (paintField u.2.1 k))),
        (slotNames xs es l M).map (fun k=>(k,List.ofFn (u.2.2 k)))⟩,tail) := by
  simp only [receiveSheet,serializeSupply,List.append_assoc,parseFields_read]

def clockAddressCount (v R M N T:ℕ):=R*((N+1)*((M*v+2)*(T*(M*v))))
def paintAddressCount (v l M t:ℕ):=(l+4)*(t*(M*v))
def slotAddressCount (v e l M:ℕ):=e*((l+4)*(M*v))
theorem supplyCounts (xs:List X) (es:List E) (R M N l T t:ℕ):
    (clockNames xs R M N T).length=clockAddressCount xs.length R M N T ∧
    (paintNames xs l M t).length=paintAddressCount xs.length l M t ∧
    (slotNames xs es l M).length=slotAddressCount xs.length es.length l M := by
  simp only [clockNames,dealNames,batchKeys,paintNames,slotNames,clockAddressCount,paintAddressCount,slotAddressCount,
    List.length_product,List.length_cons,List.length_map,List.length_finRange]
  exact ⟨by first | rfl | trivial | omega,by first | rfl | trivial,by first | rfl | trivial⟩

def supplyParseBill (v e R M N l w T t:ℕ):=
  let c:=clockAddressCount v R M N T;let p:=paintAddressCount v l M t;let g:=slotAddressCount v e l M
  (2+c*(5+3*(M+5)))+(2+p*(5+3*(M+5)))+(2+g*(5+3*w))+12*(c+p+g+v+e+R+M+N+l+w+T+t+2)^2+9

theorem receiveSheet_fee (xs:List X) (es:List E) (R M N l w T t:ℕ) (u:Word):
    (receiveSheet xs es R M N l w T t u).2≤supplyParseBill xs.length es.length R M N l w T t := by
  let c:=parseFields (M+5) (clockNames xs R M N T) u
  let p:=parseFields (M+5) (paintNames xs l M t) c.1.2
  have P:=parseFields_work (M+5) (clockNames xs R M N T) u
  have Q:=parseFields_work (M+5) (paintNames xs l M t) c.1.2
  have G:=parseFields_work w (slotNames xs es l M) p.1.2
  obtain ⟨C,E,F⟩:=supplyCounts xs es R M N l T t
  unfold receiveSheet supplyParseBill;dsimp only
  simpa only [C,E,F] using Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add P Q) G)
      (12*((clockNames xs R M N T).length+(paintNames xs l M t).length+(slotNames xs es l M).length+
        xs.length+es.length+R+M+N+l+w+T+t+2)^2)) 9

#print axioms receiveSheet_spec
#print axioms receiveSheet_fee
end KiwiLean.R412.BitWork
