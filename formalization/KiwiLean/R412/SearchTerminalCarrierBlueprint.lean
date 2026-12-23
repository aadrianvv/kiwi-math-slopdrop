import KiwiLean.R412.SearchTerminalCarrierEnd
import KiwiLean.R412.SearchTerminalCarrierTests
import KiwiLean.R412.SearchTerminalScriptRunBins

/-! Full original terminal branch under the same ordered names and
genuinely bijective test/source/edge/host carriers. No new name selected. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Perturbation.Exact.Carrier
open Routing Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
variable {X X' E E' B G F F' Y Y' V A Q Q' : Type}
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G]
  [Fintype Q] [Fintype Q']
variable (i : X≃X') (j : E≃E') (h : F≃F') (k : B≃G) (y : Y≃Y') (q : Q≃Q')
variable {l M m gsize : ℕ}

def blueprint (J : Blueprint X E A F B) : Blueprint X' E' A F' G where
  port:=ports i j J.port
  name:=name i j∘J.name
  picks:=J.picks
  left:=i∘J.left∘j.symm
  right:=i∘J.right∘j.symm
  closed:=J.closed∘j.symm
  edges:=J.edges.map j
  piece:=h∘J.piece∘j.symm
  src:=i.sumCongr k∘J.src∘h.symm
  dst:=i.sumCongr k∘J.dst∘h.symm
  d:=Greedy.mappedDist i J.d
  size:=J.size

def orders (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ) (e : E) :=
  (Lane.ofDisplay (s.display J.port J.name J.picks) rows U e (J.left e) (J.right e) (J.closed e)).greedy J.d

def frame (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ) :=
  Frame.render J.edges J.piece J.src J.dst J.closed J.d J.size (orders J s rows U)

theorem blueprint_orders (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ) (e : E) :
    orders (blueprint i j h k J) (accepted i j s) (rows.map i) U (j e)=(orders J s rows U e).map i := by
  unfold orders
  change (Lane.ofDisplay ((accepted i j s).display (ports i j J.port) (name i j∘J.name) J.picks) (rows.map i)
    U (j e) (i (J.left (j.symm (j e)))) (i (J.right (j.symm (j e)))) (J.closed (j.symm (j e)))).greedy
      (Greedy.mappedDist i J.d)=_
  rw [Equiv.symm_apply_apply]
  exact lane_order_map i j s J.port J.name J.picks rows U e (J.left e) (J.right e) (J.closed e) J.d

theorem blueprint_frame (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ) :
    frame (blueprint i j h k J) (accepted i j s) (rows.map i) U =
      ((frame J s rows U).rename (i.sumCongr k)).reedge h := by
  have E : orders (blueprint i j h k J) (accepted i j s) (rows.map i) U =
      fun e=>(orders J s rows U (j.symm e)).map i := by
    funext e
    obtain ⟨e,rfl⟩:=j.surjective e
    rw [Equiv.symm_apply_apply,blueprint_orders]
  unfold frame
  rw [E]
  exact Frame.render_rename i j h k J.edges J.piece J.src J.dst J.closed J.d J.size (orders J s rows U)

def finish (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ)
    (D : Diagram Y F) (u : Y→X⊕B) (g : Adj V) (mt : V→X⊕B) (limit : ℕ) :
    Option (Frame (X⊕B) F×ℚ) :=
  let Z:=frame J s rows U
  (Z.verify D u g mt limit).map (fun q=>(Z,q))

theorem blueprint_finish (J : Blueprint X E A F B) (s : Accepted X E M m l gsize) (rows : List X) (U : ℚ)
    (D : Diagram Y F) (u : Y→X⊕B) (g : Adj V) (mt : V→X⊕B) (limit : ℕ) :
    finish (blueprint i j h k J) (accepted i j s) (rows.map i) U (D.renameHost y h)
      ((i.sumCongr k)∘u∘y.symm) g ((i.sumCongr k)∘mt) limit=
    (finish J s rows U D u g mt limit).map (fun q=>((q.1.rename (i.sumCongr k)).reedge h,q.2)) := by
  unfold finish
  dsimp only
  rw [blueprint_frame,frame_verify_map]
  simp [Option.map_map,Function.comp_def]

theorem guard_finish (Z : Bins X E Q) (s : Accepted X E M m l gsize) (ok : Bool)
    (J : Blueprint X E A F B) (rows : List X) (U : ℚ)
    (D : Diagram Y F) (u : Y→X⊕B) (g : Adj V) (mt : V→X⊕B) (limit : ℕ) :
    (if ok&&(tests q (bins i j Z)).permit l M gsize then
        if (tests q (bins i j Z)).crowded (paint i s.colors) (grid i j s.grid) then none else
          some (finish (blueprint i j h k J) (accepted i j s) (rows.map i) U (D.renameHost y h)
            ((i.sumCongr k)∘u∘y.symm) g ((i.sumCongr k)∘mt) limit)
      else some none)=
    (if ok&&Z.permit l M gsize then
        if Z.crowded s.colors s.grid then none else some (finish J s rows U D u g mt limit)
      else some none).map (Option.map (fun q=>((q.1.rename (i.sumCongr k)).reedge h,q.2))) := by
  rw [tests_permit,bins_permit,tests_crowded,bins_crowded]
  split <;> try rfl
  split
  · rfl
  · rw [blueprint_finish];rfl

#print axioms blueprint_finish
#print axioms guard_finish
end KiwiLean.R412.Perturbation.Exact.Carrier
