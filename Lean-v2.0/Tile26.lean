import Tiles
namespace G.Grid
set_option maxHeartbeats 30000000
def Tile26 : Tree := (.out ⟨883043576115,942809159434,975386974487,1000000000001,559531914638,777778222222⟩)
theorem passTile26 : run true ⟨333333000000,469291000000,0,220500000000⟩ Tile26 = true := by decide +kernel
end G.Grid
