import KiwiLean.R412.SearchTapeSupplyRows
import KiwiLean.R412.SearchRawBlocks

/-! A true isomorphism to a consecutive flat sequence of independent
fair bits. Its *forward* map is the explicit serialization, not a
classically chosen enumeration of the tensor. The parser goes in the
opposite direction by reading the stream in order. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation.Exact Adaptive
variable {X E:Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {M N m l w T t:ℕ}

theorem rawSequence_size {K:Type} {b:ℕ} (u:K→CoinField b) (ks:List K):
    (rawSequence u ks).length=ks.length*b := by
  induction ks with
  | nil=>simp [rawSequence]
  | cons k ks ih=>simp only [rawSequence,List.flatMap_cons,List.length_append,List.length_ofFn,
      List.length_cons,Nat.succ_mul] at ih ⊢;rw [ih,Nat.add_comm]

theorem serializeSupply_size (xs:List X) (es:List E) (nx:xs.length=Fintype.card X) (ne:es.length=Fintype.card E)
    (u:RawSupply X E M N m l w T t):
    (serializeSupply xs es u).length=supplyBits (Fintype.card X) (Fintype.card E) M N m l w T t := by
  obtain ⟨c,p,g⟩:=supplyCounts xs es (outer m (cutBound N (Fintype.card X))) M N l T t
  rw [serializeSupply,List.length_append,List.length_append,rawSequence_size,rawSequence_size,rawSequence_size,c,p,g,nx,ne]
  unfold clockAddressCount paintAddressCount slotAddressCount supplyBits RandomClock.tapeBits Kit.bits paintBits
  ring

private theorem fieldsMap_ext {K:Type} {b:ℕ} (u v:K→CoinField b) (ks:List K)
    (h:ks.map (fun k=>(k,List.ofFn (u k)))=ks.map (fun k=>(k,List.ofFn (v k)))) {k:K} (hk:k∈ks) :
    u k=v k := by
  induction ks with
  | nil=>contradiction
  | cons a r ih=>
    have H:=List.cons.inj h
    rcases List.mem_cons.mp hk with rfl|hr
    · simpa using congrArg Prod.snd H.1
    exact ih H.2 hr

theorem serializeSupply_inj (xs:List X) (es:List E) (xx:∀x,x∈xs) (ee:∀e,e∈es) :
    Function.Injective (serializeSupply (M:=M) (N:=N) (m:=m) (l:=l) (w:=w) (T:=T) (t:=t) xs es) := by
  intro u v h
  have H:=(receiveSheet_spec xs es u []).symm.trans ((congrArg (fun z=>(receiveSheet xs es
    (outer m (cutBound N (Fintype.card X))) M N l w T t (z++[])).1) h).trans (receiveSheet_spec xs es v []))
  have C:=congrArg (fun z=>z.1.clock) H;have P:=congrArg (fun z=>z.1.paint) H;have G:=congrArg (fun z=>z.1.slot) H
  apply Prod.ext
  · funext i j;apply Prod.ext
    · funext a q d x
      exact fieldsMap_ext (clockField u.1) (clockField v.1) _ C (clockNames_all xs xx (i,j,some a,q,d,x))
    funext q d x
    exact fieldsMap_ext (clockField u.1) (clockField v.1) _ C (clockNames_all xs xx (i,j,none,q,d,x))
  apply Prod.ext
  · funext j q d x
    exact fieldsMap_ext (paintField u.2.1) (paintField v.2.1) _ P (paintNames_all xs xx (j,q,d,x))
  funext k;exact fieldsMap_ext u.2.2 v.2.2 _ G (slotNames_all xs xx es ee k)

def indexBits (a:Word) {n:ℕ} (h:a.length=n) (i:Fin n):Bool:=a.get (i.cast h.symm)
theorem indexBits_full (a:Word) {n:ℕ} (h:a.length=n) : List.ofFn (indexBits a h)=a := by
  subst n;exact List.ofFn_get a

variable {V V₀ E₀:Type} {H:Routing.Diagram V₀ E₀}
noncomputable def flatCode (C:Routing.Code V H) (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) : CodeFields C ≃ CoinField C.words := by
  let f (u:CodeFields C):CoinField C.words:=indexBits (serializeSupply xs es u) (serializeSupply_size xs es nx ne u)
  have I:Function.Injective f := by
    intro u v h;apply serializeSupply_inj xs es Xall Eall
    exact (indexBits_full _ _).symm.trans ((congrArg List.ofFn h).trans (indexBits_full _ _))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨I,by rw [code_card];simp [CoinField]⟩)

theorem flatCode_forward (C:Routing.Code V H) (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (u:CodeFields C) :
    List.ofFn (flatCode C xs es Xall Eall nx ne u)=serializeSupply xs es u :=
  indexBits_full _ _

#print axioms serializeSupply_inj
#print axioms flatCode_forward
end KiwiLean.R412.BitWork
