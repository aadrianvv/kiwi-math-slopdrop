import KiwiLean.R404.Dec23GPSLocalPivotArms
/-! Flooding every site strictly outside a square, while retaining its
true boundary bits, trades the first-hit target for any farther shell.
This makes closed separator flanks true inside the original board, not
artificial boundary arcs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem outward_step (c z:Site):∃y,adjacent z y ∧ latticeDist c y=latticeDist c z+1:=by
  have step(d:ℤ):∃e:ℤ,|e|=1 ∧ (d+e).natAbs=d.natAbs+1:=by
    cases d with
    | ofNat n=>exact ⟨1,by norm_num,rfl⟩
    | negSucc n=>exact ⟨-1,by norm_num,by simp;omega⟩
  let a:=(z.1-c.1).natAbs
  let b:=(z.2-c.2).natAbs
  rcases le_total b a with h|h
  · obtain ⟨e,unit,push⟩:=step (z.1-c.1)
    refine ⟨(z.1+e,z.2),Or.inl ⟨by simpa only [add_sub_cancel_left] using unit,rfl⟩,?_⟩
    change max (z.1+e-c.1).natAbs b=max a b +1
    rw [show z.1+e-c.1=(z.1-c.1)+e by ring,push,max_eq_left h,max_eq_left (h.trans (Nat.le_succ a))]
  · obtain ⟨e,unit,push⟩:=step (z.2-c.2)
    refine ⟨(z.1,z.2+e),Or.inr (Or.inl ⟨rfl,by simpa only [add_sub_cancel_left] using unit⟩),?_⟩
    change max a (z.2+e-c.2).natAbs=max a b+1
    rw [show z.2+e-c.2=(z.2-c.2)+e by ring,push,max_eq_right h,max_eq_right (h.trans (Nat.le_succ b))]

theorem outward_walk {c b:Site}{T:ℕ}(bd:latticeDist c b=T)(n:ℕ):
    ∃y,latticeDist c y=T+n ∧ Walk (insert b (boxAround c T)ᶜ) b y:=by
  induction n with
  | zero=>exact ⟨b,by simpa only [add_zero] using bd,Walk.refl (mem_insert _ _)⟩
  | succ n ih=>
    obtain ⟨z,dist,path⟩:=ih
    obtain ⟨y,edge,far⟩:=outward_step c z
    refine ⟨y,by omega,path.tail edge (Or.inr ?_)⟩
    change ¬latticeDist c y≤T
    omega

def flood (D:Set Site)(w:Config):Config:=fun y=>if y∈D then w y else true

theorem flood_update {D:Set Site}{x:Site}(mem:x∈D)(w:Config)(b:Bool):
    flood D (update w x b)=update (flood D w) x b:=by
  funext y
  by_cases eq:y=x
  · subst y;simp [flood,mem]
  · simp only [flood,Function.update_of_ne eq]

theorem flood_extends_target {c:Site}{T n:ℕ}{w:Config}(t1:1≤T)(np:0<n):
    connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} w ↔
    connects univ (boxAround c 1) {y|latticeDist c y=T+n} (flood (boxAround c T) w):=by
  let D:=boxAround c T
  constructor
  · rintro ⟨a,ha,b,hb,path⟩
    obtain ⟨y,far,tail⟩:=outward_walk hb n
    refine ⟨a,ha,y,far,(path.mono ?_).trans (tail.mono ?_)⟩
    · intro z hz
      exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left hz.2] using hz.1,mem_univ _⟩
    · intro z hz
      refine ⟨?_,mem_univ _⟩
      rcases hz with eq|out
      · subst z
        have h:=path.target_mem
        simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left h.2] using h.1
      · simp only [openSites,mem_ofPred_eq,flood,ite_eq_right out]
  · rintro ⟨a,ha,b,hb,path⟩
    obtain ⟨z,far,part⟩:=walk_first_hit_radius_prefix path (show a∈D from (show latticeDist c a≤1 from ha).trans t1)
      (show b∉D by intro h;have hi:latticeDist c b≤T:=h;have ho:latticeDist c b=T+n:=hb;omega)
    refine ⟨a,ha,z,far,part.mono ?_⟩
    intro y hy
    exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left hy.2] using hy.1.1,hy.2⟩

#print axioms outward_walk
#print axioms flood_extends_target
end KiwiLean.R404.Triangular.ArmMenger