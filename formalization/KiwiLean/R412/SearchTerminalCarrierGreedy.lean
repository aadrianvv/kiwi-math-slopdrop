import KiwiLean.R412.GreedyRun

/-! Exact stable first-minimum and immediate insertion order under
a bijection of physical names, even on ties and repeated identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Greedy
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] (i : X≃Y) (d : X→X→ℕ)

def mappedDist : Y→Y→ℕ:=fun x y=>d (i.symm x) (i.symm y)

theorem least_map (p : X×X) (r : List (X×X)) :
    least (mappedDist i d) (Prod.map i i p) (r.map (Prod.map i i))=Prod.map i i (least d p r) := by
  induction r generalizing p with
  | nil=>rfl
  | cons q r ih=>
    simp only [List.map_cons,least,Prod.map_fst,Prod.map_snd,mappedDist,Equiv.symm_apply_apply]
    split <;> exact ih _

theorem place_map (x y : X) (r : List X) :
    place (i x) (i y) (r.map i)=(place x y r).map i := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    by_cases h:a=x
    · simp [place,h]
    · have h':i a≠i x:=fun h'=>h (i.injective h')
      simp [place,h,h',ih]

theorem erase_map_exact (x : X) (r : List X) :
    (r.map i).erase (i x)=(r.erase x).map i := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    by_cases h:a=x
    · subst a;simp
    · have h':i a≠i x:=fun h'=>h (i.injective h')
      simp [h,h',ih]

private theorem product_map_exact (l r : List X) :
    (l.map i).product (r.map i)=(l.product r).map (Prod.map i i) := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change ((r.map i).map (fun y=>(i x,y)))++(l.map i).product (r.map i)=
      ((r.map (fun y=>(x,y)))++l.product r).map (Prod.map i i)
    rw [List.map_append,ih]
    simp [List.map_map,Function.comp_def,Prod.map]

theorem run_map (k : ℕ) (l r : List X) :
    run (mappedDist i d) k (l.map i) (r.map i)=(run d k l r).map i := by
  induction k generalizing l r with
  | zero=>rfl
  | succ k ih=>
    cases l with
    | nil=>cases r <;> rfl
    | cons x l=>
      cases r with
      | nil=>rfl
      | cons y r=>
        simp only [List.map_cons,run]
        have H:=least_map i d (x,y) ((x::l).product (y::r))
        rw [←product_map_exact] at H
        change least (mappedDist i d) (i x,i y) ((i x::l.map i).product (i y::r.map i))=_ at H
        rw [H]
        simp only [Prod.map_fst,Prod.map_snd]
        rw [←List.map_cons,←List.map_cons,place_map,erase_map_exact,ih]

theorem order_map (r : List X) :
    order (mappedDist i d) (r.map i)=(order d r).map i := by
  cases r with
  | nil=>rfl
  | cons x r=>
    simp only [List.map_cons,order,List.length_map]
    exact run_map i d r.length [x] r

#print axioms order_map
end KiwiLean.R412.Routing.Greedy
