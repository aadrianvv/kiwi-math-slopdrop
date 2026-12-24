import KiwiLean.R412.SearchRawClockTable

/-! The route dictionary depends only on the host. A template vertex is
either one of two input slots or a private host peg. Substitution preserves
every projected leg, including repeated ones. No enumeration of subsets of
input vertices, path search or dynamic LP point is involved. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {h : ℕ} (b : Shape h) {X Y : Type}
def mapLeg (f : X→Y) (u : b.Cells×b.Points (X:=X)×b.Points (X:=X)) :=
  (u.1,Sum.map f id u.2.1,Sum.map f id u.2.2)
theorem mapLocal (f : X→Y) (e : b.Cells) (x : b.Points (X:=X)) :
    Sum.map f id (b.localProject e x)=b.localProject e (Sum.map f id x) := by cases x <;>rfl
theorem mapRouteLeg (f : X→Y) (e : b.Cells) (x y : b.Points (X:=X)) :
    b.mapLeg f (b.routeLeg e x y)=b.routeLeg e (Sum.map f id x) (Sum.map f id y) := by
  simp only [mapLeg,routeLeg,mapLocal]
namespace WordOrder
variable {b} (s : b.WordOrder)
theorem mapBlock (f : X→Y) (c : b.Palette) (ls : List b.RawRays) (x y : b.Points (X:=X)) :
    (s.block c ls x y).map (b.mapLeg f)=s.block c ls (Sum.map f id x) (Sum.map f id y) := by
  simp only [block,List.map_append,List.map_map,Function.comp_def,b.mapRouteLeg]
theorem mapCross (f : X→Y) (a c : b.RawRays) :
    (s.cross (X:=X) a c).map (b.mapLeg f)=s.cross (X:=Y) a c := by
  simp only [cross,List.map_map,Function.comp_def,b.mapRouteLeg]
  rfl
theorem mapInner (f : X→Y) (a : b.RawRays) (ls : List b.RawRays) (c : b.RawRays) :
    (s.inner (X:=X) a ls c).map (b.mapLeg f)=s.inner (X:=Y) a ls c := by
  induction ls generalizing a with
  | nil=>exact s.mapCross f a c
  | cons q ls ih=>
    simp only [inner,List.map_append,List.map_cons,List.map_nil,s.mapCross,b.mapRouteLeg,ih]
    rfl
theorem mapLocalWord (f : X→Y) (t : b.Points (X:=X)→b.Palette) (u : b.Points (X:=Y)→b.Palette)
    (x y : b.Points (X:=X)) (hx:t x=u (Sum.map f id x)) (a : Option b.RawRays) :
    (s.localWord t x y a).map (b.mapLeg f)=s.localWord u (Sum.map f id x) (Sum.map f id y) a := by
  cases a with
  | none=>simpa only [localWord,hx] using s.mapBlock f (t x) (s.out (t x)) x y
  | some a=>
    simp only [localWord,List.map_append,List.map_cons,List.map_nil,s.mapBlock,b.mapRouteLeg]
    rfl
theorem mapFull (f : X→Y) (t : b.Points (X:=X)→b.Palette) (u : b.Points (X:=Y)→b.Palette)
    (x y : b.Points (X:=X)) (hx:t x=u (Sum.map f id x)) (a : Route b.RawRays) :
    (s.full t x y a).map (b.mapLeg f)=s.full u (Sum.map f id x) (Sum.map f id y) a := by
  cases a with
  | stay=>exact s.mapLocalWord f t u x y hx none
  | single a=>exact s.mapLocalWord f t u x y hx (some a)
  | many a ls c=>
    simp only [full,arm,List.map_append,List.map_cons,List.map_nil,s.mapBlock,s.mapInner,b.mapRouteLeg]
    rfl
end WordOrder

def token (q : Bool) : b.Points (X:=X)→b.Points (X:=Bool)
  | .inl _=>.inl q
  | .inr v=>.inr v
def unpeg (o : X) : b.Points (X:=X)→X
  | .inl v=>v
  | .inr _=>o
def fill (o : X) (x y : b.Points (X:=X)) : Bool→X
  | false=>b.unpeg o x
  | true=>b.unpeg o y
theorem token_left (o : X) (x y : b.Points (X:=X)) :
    Sum.map (b.fill o x y) id (b.token false x)=x := by cases x <;>rfl
theorem token_right (o : X) (x y : b.Points (X:=X)) :
    Sum.map (b.fill o x y) id (b.token true y)=y := by cases y <;>rfl

/-- Host-only word: both slot-or-peg names and the two tag values have
cardinality bounded just in terms of h. -/
noncomputable def chartTemplate (q : b.Palette) (l r : b.Points (X:=Bool)) (a : Route b.RawRays) :=
  b.standardWords.full (fun _=>q) l r a
theorem substitute_template (o : X) (t : b.Points (X:=X)→b.Palette)
    (x y : b.Points (X:=X)) (a : Route b.RawRays) :
    (b.chartTemplate (t x) (b.token false x) (b.token true y) a).map (b.mapLeg (b.fill o x y)) =
    b.standardWords.full t x y a := by
  have E:=b.standardWords.mapFull (b.fill o x y) (fun _=>t x) t (b.token false x) (b.token true y)
    (by rw [b.token_left]) a
  simpa only [chartTemplate,b.token_left,b.token_right] using E
def tagAllowed (u v : b.Palette) : Route b.RawRays→Bool
  | .stay=>decide (u=v)
  | .single a=>decide (b.ends.src a=u ∧ b.ends.dst a=v)
  | .many a mid c=>decide (b.ends.src a=u ∧ b.ends.dst c=v) && b.legalTurns a mid c
theorem allowed_actual (t : b.Points (X:=X)→b.Palette) (x y : b.Points (X:=X)) (a : Route b.RawRays) :
    b.tagAllowed (t x) (t y) a=b.pathBit t x y a := by cases a <;>rfl
noncomputable def templateRoutes (u v : b.Palette) :=
    (Route.candidates b.RawRays).toList.filter (b.tagAllowed u v)
theorem templateRoutes_actual (t : b.Points (X:=X)→b.Palette) (x y : b.Points (X:=X)) :
    (b.templateRoutes (t x) (t y)).toFinset=b.chartSet t (Route.candidates b.RawRays) x y := by
  classical
  ext a
  simp only [templateRoutes,List.mem_toFinset,List.mem_filter,Finset.mem_toList,chartSet,Finset.mem_filter,
    b.allowed_actual]
#print axioms substitute_template
#print axioms templateRoutes_actual
end KiwiLean.R412.Routing.Diagram.Search.Shape
