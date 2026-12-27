import Tiles
namespace G.Grid
set_option maxHeartbeats 30000000
def Tile13 : Tree := (.out ⟨823757884397,854032289554,816036763877,862680089895,357154104213,458742303200⟩)
theorem passTile13 : run false ⟨520220000000,566941750000,505750000000,578000000000⟩ Tile13 = true := by decide +kernel
end G.Grid
