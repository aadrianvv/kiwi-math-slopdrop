import KiwiLean.S0047.FiniteSources

namespace KiwiLean.S0047.FiniteCore.Slim27.Twist
noncomputable section

structure Frame where
  top : List ℕ
  mid : List ℕ
  bot : List ℕ
  extra : List ℕ
  upper : List ℕ
  lower : List ℕ
  lo : ℕ
  hi : ℕ
  start : ℕ
  stop : ℕ

namespace Frame

def ds (f : Frame) := f.upper ++ f.lower

end Frame
structure Scheme where
  index : Fin 55
  pair : Frame
  split : Frame

namespace Scheme

def useAt (s : Scheme) (x : ℕ) : Frame := if x=2 then s.pair else s.split

end Scheme
def table27 : Scheme := ⟨17,
  ⟨[8,6],[4,3],[2,2,1,1],[2,1],[14],[2,2,2,1],2,4,5,8⟩,
  ⟨[8,6],[4,3],[2,2,1,1],[2,1],[8,6],[2,2,2,1],2,4,5,8⟩⟩


end
end KiwiLean.S0047.FiniteCore.Slim27.Twist
