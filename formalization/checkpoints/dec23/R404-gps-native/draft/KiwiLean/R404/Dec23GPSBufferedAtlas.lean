import KiwiLean.R404.Dec23GPSIndexedPatchRead

/-! No identity between the lattice approximation of an intersection and
the intersection of two approximations. The independently discretized
connector lies strictly inside both parent patches and contains inner
physical path segments. Its enumerated large clusters provide the edges.
The inner and outer physical answers are a literal sandwich. -/
noncomputable section
open Real Set Relation Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J V E I:Type*}

/-- True maximal occupied components in one patch that share any site
must coincide. Duplicate prelimit representations cannot create a new edge. -/
theorem patch_owner_unique (U:Set Site) (P:J→Set Site) (patch:V→J) (sites:V→Set Site)
    (inject:Injective (fun v=>(patch v,sites v)))
    (actual:∀v,∃x,sites v=baseComponent (U∩P (patch v)) x)
    {a b:V} (eq:patch a=patch b) {s:Site} (sa:s∈sites a) (sb:s∈sites b):a=b:=by
  obtain ⟨x,xa⟩:=actual a;obtain ⟨y,yb⟩:=actual b
  rw [xa,eq] at sa;rw [yb] at sb
  have join:Walk (U∩P (patch b)) x y:=(show Walk _ _ s from sa).trans (show Walk _ _ s from sb).symm
  apply inject;apply Prod.ext eq
  dsimp only;rw [xa,yb,eq]
  ext z;exact ⟨fun h=>join.symm.trans h,fun h=>join.trans h⟩

theorem buffered_atlas (D U O:Set Site) (P:J→Set Site) (K:J→J→Set Site)
    (pick:Site→J) (h:ℕ) (pos:0<h)
    (safe:∀j,U∩P j⊆O) (inside:D⊆U)
    (parentCover:∀x∈D,D∩boxAround x h⊆P (pick x))
    (deep:∀x∈D,∀y∈D,adjacent x y→D∩boxAround x h⊆K (pick x) (pick y))
    (nested:∀i j,U∩K i j⊆(U∩P i)∩P j)
    (patch:V→J) (sites:V→Set Site) (inject:Injective (fun v=>(patch v,sites v)))
    (parents:∀v,∃x,sites v=baseComponent (U∩P (patch v)) x)
    (found:∀j x,wide h (baseComponent (U∩P j) x)→
      ∃u,patch u=j ∧ sites u=baseComponent (U∩P j) x)
    (left right:E→V) (pieces:E→Set Site)
    (edge:∀e,(pieces e).Nonempty ∧ pieces e⊆sites (left e)∩sites (right e))
    (children:∀j k x,wide h (baseComponent (U∩K j k) x)→
      ∃e,patch (left e)=j ∧ patch (right e)=k ∧ pieces e=baseComponent (U∩K j k) x)
    (A:I→Set Site) (i j:I) (gap:∀a∈A i,∀b∈A j,2*h≤latticeDist a b):
    (common D A→finiteRead left right (fun k v=>(A k∩sites v).Nonempty)) ∧
    (finiteRead left right (fun k v=>(A k∩sites v).Nonempty)→common O A):=by
  constructor
  · rintro ⟨z,_,H⟩
    obtain ⟨a,ma,za⟩:=H i;obtain ⟨b,mb,zb⟩:=H j
    have AB:=za.symm.trans zb;have G:=gap a ma b mb
    have far {x:Site} (ax:Walk D a x):∃y,latticeDist x y=h ∧ Walk (D∩boxAround x h) x y:=by
      have use {t:Site} (Q:Walk D x t) (dt:h≤latticeDist x t):=
        (Q.prefix_latticeDist pos).resolve_left (fun H=>dt.not_gt H.1)
      by_cases dist:h≤latticeDist x a
      · exact use ax.symm dist
      · have d:=latticeDist_triangle a x b;rw [latticeDist_comm a x] at d
        exact use (ax.symm.trans AB) (by omega)
    have owner {x:Site} (ax:Walk D a x):∃v,patch v=pick x ∧ sites v=baseComponent (U∩P (pick x)) x:=by
      obtain ⟨w,d,W⟩:=far ax
      have sub:D∩boxAround x h⊆U∩P (pick x):=fun _ hx=>⟨inside hx.1,parentCover x ax.target_mem hx⟩
      have Q:Walk (U∩P (pick x)) x w:=W.mono sub
      exact found _ _ ⟨x,Walk.refl Q.1,w,Q,d.ge⟩
    let name(x:Site):V:=if ax:Walk D a x then (owner ax).choose else (owner (Walk.refl za.target_mem)).choose
    have records {x:Site} (ax:Walk D a x):patch (name x)=pick x ∧ sites (name x)=baseComponent (U∩P (pick x)) x:=by
      simpa only [name,dite_eq_left ax] using (owner ax).choose_spec
    have stop {x:Site} (ax:Walk D a x):x∈sites (name x):=by
      rw [(records ax).2]
      exact Walk.refl ⟨inside ax.target_mem,parentCover _ ax.target_mem ⟨ax.target_mem,by simp [boxAround,latticeDist_self]⟩⟩
    have step {x y:Site} (ax:Walk D a x) (ad:adjacent x y) (hy:y∈D):sameEdge left right (name x) (name y):=by
      obtain ⟨w,d,W⟩:=far ax
      let S:=U∩K (pick x) (pick y)
      have sub:D∩boxAround x h⊆S:=fun _ hz=>⟨inside hz.1,deep x ax.target_mem y hy ad hz⟩
      have Q:Walk S x w:=W.mono sub
      obtain ⟨e,pl,pr,pe⟩:=children (pick x) (pick y) x ⟨x,Walk.refl Q.1,w,Q,d.ge⟩
      have ye:=records (ax.tail ad hy)
      have ep:x∈pieces e:=pe ▸ Walk.refl Q.1
      have pair: x∈sites (left e)∩sites (right e):=(edge e).2 ep
      have both:=nested (pick x) (pick y) Q.1
      have yOpen:y∈U∩P (pick y):=⟨inside hy,parentCover _ hy ⟨hy,by simp [boxAround,latticeDist_self]⟩⟩
      have xx:x∈sites (name y):=by
        rw [ye.2]
        exact (Walk.refl yOpen).tail (adjacent_symm ad) ⟨both.1.1,both.2⟩
      exact ⟨e,patch_owner_unique U P patch sites inject parents (pl.trans (records ax).1.symm) pair.1 (stop ax),
        patch_owner_unique U P patch sites inject parents (pr.trans ye.1.symm) pair.2 xx⟩
    have route {w:Site} (aw:Walk D a w):ReflTransGen (sameEdge left right) (name a) (name w):=by
      have go {s:Site} (trail:ReflTransGen (fun v w=>adjacent v w ∧ w∈D) a s):
          ReflTransGen (sameEdge left right) (name a) (name s):=by
        induction trail with
        | refl=>exact .refl
        | tail t next ih=>exact ih.tail (step ⟨aw.1,t⟩ next.1 next.2)
      exact go aw.2
    refine ⟨name a,?_⟩;intro k
    obtain ⟨t,mt,zt⟩:=H k
    have at' :=za.symm.trans zt
    exact ⟨name t,⟨t,mt,stop at'⟩,route at'⟩
  · rintro ⟨v,H⟩
    have walk {v:V} {s t:Site} (a:s∈sites v) (b:t∈sites v):Walk O s t:=by
      obtain ⟨x,phys⟩:=parents v;rw [phys] at a b
      exact ((show Walk (U∩P (patch v)) x s from a).symm.trans b).mono (safe _)
    obtain ⟨w,⟨a,_,aw⟩,path⟩:=H i
    have backwards {y:V} (r:ReflTransGen (sameEdge left right) v y):
        ∀s∈sites y, ∃z∈sites v,Walk O z s:=by
      induction r with
      | refl=>exact fun s hs=>⟨s,hs,walk hs hs⟩
      | tail _ e ih=>
        obtain ⟨k,rfl,rfl⟩:=e;obtain ⟨x,hx⟩:=(edge k).1
        have both:=(edge k).2 hx
        obtain ⟨z,hz,wo⟩:=ih x both.1
        exact fun _ ht=>⟨z,hz,wo.trans (walk both.2 ht)⟩
    obtain ⟨base,hbase,old⟩:=backwards path a aw
    refine ⟨base,old.1,?_⟩;intro k
    obtain ⟨u,⟨s,hs,sp⟩,path⟩:=H k
    obtain ⟨z,hz,reach⟩:=backwards path s sp
    exact ⟨s,hs,(walk hbase hz).trans reach⟩

#print axioms patch_owner_unique
#print axioms buffered_atlas
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
