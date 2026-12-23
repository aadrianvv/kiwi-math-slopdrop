import KiwiLean.R404.Dec23GPSLocalSurgery

/-! Simultaneous mesoscopic replacement of a genuinely finite cloud
of marked lattice vertices separated by collars. Valid for ANY bit
assignment, hence for the entire near-critical time window at once.
All conditions refer to the unmodified initial configuration and the
positions of the marks. There is no random graph-stability hypothesis. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

def footprint (paint:Finset Site) (r:ℕ) (i:Site):Set Site :=
  if i∈paint then boxAround i r else {i}

/-- Some sites have already been blown up to balls; others are still
individual toggles. The disjunction is also defined for overlapping
footprints; the comparison theorem assumes honest disjoint collars. -/
def coloured (F paint:Finset Site) (r:ℕ) (domain:Set Site) (u st:Config) (b:Bool):Set Site :=
  {z|z∈domain ∧ ((u z=b ∧ ∀i∈F,z∉footprint paint r i) ∨
    ∃i∈F,z∈footprint paint r i ∧ st i=b)}

theorem inside_foot (P:Finset Site) (r:ℕ) (i:Site): footprint P r i⊆boxAround i r := by
  by_cases h:i∈P
  · simp [footprint,h]
  · simp only [footprint,ite_eq_right h,singleton_subset_iff]
    simp [boxAround,latticeDist_self]

private theorem palette_at {F P:Finset Site} {i z:Site} {r:ℕ} {D:Set Site} {u st:Config} {b:Bool}
    (present:i∈F) (room:z∈D) (unique:∀j∈F,j≠i→z∉footprint P r j) :
    z∈coloured F P r D u st b ↔ (if z∈footprint P r i then st i else u z)=b := by
  by_cases mem:z∈footprint P r i
  · rw [ite_eq_left mem]
    constructor
    · rintro ⟨_,⟨_,free⟩|⟨j,hj,hz,c⟩⟩
      · exact (free i present mem).elim
      · by_cases eq:j=i
        · exact eq ▸ c
        · exact (unique j hj eq hz).elim
    · exact fun col=>⟨room,Or.inr ⟨i,present,mem,col⟩⟩
  · rw [ite_eq_right mem]
    have free:∀j∈F,z∉footprint P r j:=by
      intro j hj;by_cases eq:j=i
      · exact eq ▸ mem
      · exact unique _ hj eq
    exact ⟨fun h=>h.2.elim And.left (fun ⟨j,hj,hz,_⟩=>(free j hj hz).elim),fun c=>⟨room,Or.inl ⟨c,free⟩⟩⟩

theorem point_cloud_iff_disks (F:Finset Site) {r t:ℕ} (size:r+1+1<t)
    (D:Set Site) (u st:Config) (b:Bool) {x y:Site}
    (room:∀i∈F,boxAround i t⊆D)
    (space:∀i∈F,∀j∈F,i≠j→Disjoint (boxAround i t) (boxAround j r))
    (away:∀i∈F,t≤latticeDist i x ∧ t≤latticeDist i y)
    (armed:∀i∈F,physicalArms i t u)
    (regular:∀i∈F,¬∃w:Nolin.MixedWord 5,shiftConfig i u∈Nolin.relaxedEvent w (r+1) t):
    Walk (coloured F ∅ r D u st b) x y ↔ Walk (coloured F F r D u st b) x y := by
  have build (P:Finset Site) (sub:P⊆F) :
      Walk (coloured F ∅ r D u st b) x y ↔ Walk (coloured F P r D u st b) x y := by
    induction P using Finset.induction_on with
    | empty => rfl
    | @insert i P absent IH =>
      have hi:i∈F:=sub (Finset.mem_insert_self _ _)
      refine (IH (fun j hj=>sub (Finset.mem_insert_of_mem hj))).trans ?_
      apply switch_in_domain (i:=i) u (armed i hi) size (regular i hi) b (st i) ?_ ?_ ?_ (away i hi).1 (away i hi).2
      · intro z far
        have E (j:Site) : z∈footprint P r j ↔ z∈footprint (insert i P) r j := by
          by_cases eq:j=i
          · subst j
            exact iff_of_false (fun h=>far (inside_foot _ _ _ h)) (fun h=>far (inside_foot _ _ _ h))
          · simp only [footprint,Finset.mem_insert,eq,false_or]
        change (_ ∧ ((u z=b ∧ _) ∨ _)) ↔ (_ ∧ ((u z=b ∧ _) ∨ _))
        simp_rw [E]
      · intro v hv
        have loc:i+v∈boxAround i t:=by change latticeDist i (i+v)≤t;rw [origin_dist_moved];exact hv
        have uniq:∀j∈F,j≠i→i+v∉footprint P r j:=fun j hj ne hz=>
          disjoint_left.mp (space i hi j hj ne.symm) loc (inside_foot P r j hz)
        rw [palette_at hi (room _ hi loc) uniq]
        by_cases hub:v=0
        · subst v;simp [footprint,absent]
        · have neq:i+v≠i:=fun eq=>hub (add_left_cancel (show i+v=i+0 by simpa only [add_zero] using eq))
          simp [footprint,absent,neq,hub,Function.update_of_ne hub,shiftConfig]
      · intro v hv
        have loc:i+v∈boxAround i t:=by change latticeDist i (i+v)≤t;rw [origin_dist_moved];exact hv
        have uniq:∀j∈F,j≠i→i+v∉footprint (insert i P) r j:=fun j hj ne hz=>
          disjoint_left.mp (space i hi j hj ne.symm) loc (inside_foot _ r j hz)
        rw [palette_at hi (room _ hi loc) uniq]
        have inner:i+v∈boxAround i r↔v∈boxAround 0 r:=by change latticeDist i (i+v)≤r ↔ _;rw [origin_dist_moved]
        simp only [footprint,Finset.mem_insert_self,ite_true,inner,shiftConfig]
  exact build F (fun _ h=>h)

#print axioms point_cloud_iff_disks
end KiwiLean.R404.Triangular.GPSLocal
