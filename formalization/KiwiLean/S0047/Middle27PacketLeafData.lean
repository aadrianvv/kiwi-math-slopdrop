import KiwiLean.S0047.Middle27SignedPacketKernel
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
def leafBlock0 : Array Row := #[
⟨[4,2,2,2,1,1],[6,6],true⟩,
⟨[4,1,1,1],[7],false⟩,
⟨[4,2,1,1],[7,1],false⟩,
⟨[4,2,1,1],[7,1],true⟩,
⟨[3,2,1],[6],true⟩,
⟨[5,1,1,1,1],[7,2],true⟩,
⟨[5,1,1,1,1],[7,2],false⟩,
⟨[3,1,1],[5],true⟩,
⟨[5,2,1,1,1],[7,3],true⟩,
⟨[5,2,1,1,1],[7,3],false⟩,
⟨[4,2,1,1,1,1],[6,4],false⟩,
⟨[4,3,2,1],[6,4],true⟩
]
def leafBlock1 : Array Row := #[
⟨[4,3,2,1],[6,4],false⟩,
⟨[1],[1],true⟩,
⟨[4,2,2,2,1],[6,5],true⟩,
⟨[4,3,2,2,1],[6,6],false⟩,
⟨[2,2],[4],false⟩,
⟨[3,2,2,1],[6,2],false⟩,
⟨[3,2,2,1],[6,2],true⟩,
⟨[3,2,1,1],[5,2],false⟩,
⟨[3,2,1,1],[5,2],true⟩,
⟨[2,1],[3],false⟩,
⟨[3,3,2,1],[6,3],false⟩,
⟨[3,3,2,1],[6,3],true⟩
]
def leafBlock2 : Array Row := #[
⟨[3,2,1,1],[4,3],false⟩,
⟨[3,2,1,1],[4,3],true⟩,
⟨[3,2,2,1],[5,3],false⟩,
⟨[3,2,2,1],[5,3],true⟩,
⟨[3,3,2],[7,1],true⟩,
⟨[3,1,1,1],[4,2],false⟩,
⟨[3,1,1,1],[3,3],true⟩,
⟨[5,2,1,1,1],[10],true⟩,
⟨[3,1,1],[3,2],false⟩,
⟨[3,3,3],[9],false⟩,
⟨[3,1,1],[3,2],true⟩,
⟨[3,3,2],[8],false⟩
]
def leafBlock3 : Array Row := #[
⟨[4,2,1,1],[8],false⟩,
⟨[2,2,1],[3,2],true⟩,
⟨[3,2,2,1],[4,4],true⟩,
⟨[4,2,2,1],[7,2],true⟩,
⟨[4,2,1,1],[4,4],false⟩,
⟨[4,2,1,1],[6,2],true⟩,
⟨[6,2,1,1,1,1],[12],false⟩,
⟨[4,2,2,1],[3,3,3],true⟩,
⟨[4,4,2,2],[12],false⟩,
⟨[6,1,1,1,1,1],[11],false⟩,
⟨[4,3,3,1],[11],true⟩,
⟨[4,3,2,1],[10],true⟩
]
def leafBlock4 : Array Row := #[
⟨[2,2,2],[3,3],true⟩,
⟨[5,1,1,1,1],[9],true⟩,
⟨[3,2,1],[3,3],true⟩,
⟨[3,3,1,1],[5,3],false⟩,
⟨[3,3,1,1],[4,4],true⟩,
⟨[3,3,2,1],[7,1,1],false⟩,
⟨[3,2,1],[5,1],false⟩,
⟨[3,2,2],[5,2],false⟩,
⟨[3,2,1],[4,2],true⟩,
⟨[4,1,1,1],[5,2],false⟩,
⟨[4,1,1,1],[5,2],true⟩,
⟨[3,2,1,1],[3,3,1],false⟩
]
def leafBlock5 : Array Row := #[
⟨[3,2,1],[4,1,1],true⟩,
⟨[3,3,2],[5,3],false⟩,
⟨[3,1,1],[4,1],false⟩,
⟨[2,2],[2,2],true⟩,
⟨[2,1,1],[2,2],true⟩,
⟨[3,2,1,1],[3,2,2],true⟩,
⟨[2,1],[2,1],true⟩,
⟨[3,2,1],[4,2],false⟩,
⟨[4,1,1,1],[4,3],false⟩,
⟨[5,4,3,2,1],[15],true⟩,
⟨[3,2,1],[2,2,2],true⟩,
⟨[3,2,1],[2,2,2],false⟩
]
def leafBlock6 : Array Row := #[
⟨[5,4,2,2,1],[14],true⟩,
⟨[5,3,3,1,1],[13],false⟩,
⟨[5,3,2,1,1],[12],false⟩,
⟨[3,1,1,1],[2,2,2],true⟩,
⟨[3,3,2,1],[7,2],true⟩,
⟨[4,4,3,2],[13],false⟩,
⟨[3,3,1,1],[4,2,2],true⟩,
⟨[3,3,2,1],[7,2],false⟩,
⟨[3,2,2,1],[4,2,2],true⟩,
⟨[3,3,2],[6,2],false⟩,
⟨[3,2,2,1],[3,3,2],true⟩,
⟨[4,2,1,1],[5,3],true⟩
]
def leafBlock7 : Array Row := #[
⟨[3,2,1],[3,1,1,1],true⟩,
⟨[4,2,1,1],[2,2,2,2],false⟩,
⟨[4,2,1,1],[6,2],false⟩
]
def physicalLeaf (i : ℕ) : Row := (if i < 48 then (if i < 24 then (if i < 12 then leafBlock0[i-0]! else leafBlock1[i-12]!) else (if i < 36 then leafBlock2[i-24]! else leafBlock3[i-36]!)) else (if i < 72 then (if i < 60 then leafBlock4[i-48]! else leafBlock5[i-60]!) else (if i < 84 then leafBlock6[i-72]! else leafBlock7[i-84]!)))

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
