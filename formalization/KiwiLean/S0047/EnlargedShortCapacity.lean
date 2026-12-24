import Mathlib.Tactic

/-! Any four bounded positive coin sizes 1,2,3,4 with three reserves of
size one form an interval. Six such reserves suffice for two disjoint
prescribed equal loads. In even degree operate on pairs of columns instead. -/
namespace KiwiLean.S0047.ShortCapacity

structure Stock where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

namespace Stock
def area (p:Stock) := p.a+2*p.b+3*p.c+4*p.d
def add (p q:Stock) : Stock:=⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def sub (p q:Stock) : Stock:=⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def Fits (p q:Stock) := p.a≤q.a∧p.b≤q.b∧p.c≤q.c∧p.d≤q.d
def half (p:Stock) : Stock:=⟨p.a/2,p.b/2,p.c/2,p.d/2⟩
def twice (p:Stock) : Stock:=⟨2*p.a,2*p.b,2*p.c,2*p.d⟩
def EvenParts (p:Stock) := p.a%2=0∧p.b%2=0∧p.c%2=0∧p.d%2=0

lemma pick (p:Stock) (u:ℕ) (ones:3≤p.a) (mass:u≤p.area) :
  ∃q:Stock,q.Fits p ∧ q.area=u:=by
  let d:=min p.d (u/4)
  let c:=min p.c ((u-4*d)/3)
  let b:=min p.b ((u-4*d-3*c)/2)
  let a:=u-4*d-3*c-2*b
  have hd:4*d≤u:=by dsimp [d];omega
  have hd':u-4*d≤p.a+2*p.b+3*p.c:=by dsimp [area] at mass;dsimp [d];omega
  have hc:3*c≤u-4*d:=by dsimp [c];omega
  have hc':u-4*d-3*c≤p.a+2*p.b:=by dsimp [c];omega
  have hb:2*b≤u-4*d-3*c:=by dsimp [b];omega
  have ha:a≤p.a:=by dsimp [a,b];omega
  exact ⟨⟨a,b,c,d⟩,⟨ha,min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,by dsimp [area,a];omega⟩

lemma twin (p:Stock) (u:ℕ) (ones:6≤p.a) (mass:2*u≤p.area) :
  ∃q t:Stock,(q.add t).Fits p ∧ q.area=u ∧ t.area=u:=by
  cases p with | mk a b c d =>
    change 6≤a at ones
    change 2*u≤a+2*b+3*c+4*d at mass
    by_cases small:u≤3
    · exact ⟨⟨u,0,0,0⟩,⟨u,0,0,0⟩,by dsimp [Fits,add,area] at *;omega⟩
    · let limited:Stock:=⟨a-3,b,c,d⟩
      obtain ⟨q,f,e⟩:=pick limited u (by dsimp [limited];omega) (by dsimp [limited,area] at *;omega)
      let rem:Stock:=(Stock.mk a b c d).sub q
      obtain ⟨t,g,j⟩:=pick rem u (by dsimp [rem,sub];dsimp [limited,Fits] at f;omega)
        (by dsimp [rem,sub,area,limited,Fits] at *;omega)
      exact ⟨q,t,by dsimp [add,Fits,rem,sub,limited] at *;omega,e,j⟩

def Room (p:Stock) (r:ℕ):Prop :=
  if r%2=1 then 6≤p.a∧2*r≤p.area else 6≤p.half.a∧r≤p.half.area

/-- Two independent four-row loads of exactly r cells; when r is even every
individual height is taken an even number of times in each load. -/
theorem twin_packets (p:Stock) (r:ℕ) (room:p.Room r) :
  ∃q t z:Stock,(z.add q).add t=p ∧ q.area=r ∧ t.area=r ∧
     (r%2=1∨q.EvenParts) ∧ (r%2=1∨t.EvenParts):=by
  unfold Room at room;split at room
  · rename_i h;obtain ⟨q,t,f,e,j⟩:=twin p r room.1 room.2
    exact ⟨q,t,p.sub (q.add t),by cases p;cases q;cases t;dsimp [add,sub,Fits] at *;congr 1 <;>omega,
      e,j,Or.inl h,Or.inl h⟩
  · rename_i h;obtain ⟨q,t,f,e,j⟩:=twin p.half (r/2) room.1 (by omega)
    refine ⟨q.twice,t.twice,p.sub (q.twice.add t.twice),?_,?_,?_,Or.inr ?_,Or.inr ?_⟩
    · cases p;cases q;cases t;dsimp [add,twice,sub,Fits,half] at *;congr 1 <;>omega
    · dsimp [area,twice] at *;omega
    · dsimp [area,twice] at *;omega
    · dsimp [twice,EvenParts];omega
    · dsimp [twice,EvenParts];omega

end Stock
end KiwiLean.S0047.ShortCapacity
