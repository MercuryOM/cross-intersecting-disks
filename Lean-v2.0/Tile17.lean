import Tiles
namespace G.Grid
set_option maxHeartbeats 30000000
def Tile17 : Tree := (.out ⟨807182018455,823757884398,816036763877,840459091435,303085621836,357154104214⟩)
theorem passTile17 : run false ⟨566941750000,590302625000,541875000000,578000000000⟩ Tile17 = true := by decide +kernel
end G.Grid
