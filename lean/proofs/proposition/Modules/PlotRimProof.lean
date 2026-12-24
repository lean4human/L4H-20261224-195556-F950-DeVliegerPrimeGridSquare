import PlotTransfer
import PlotRimCheck0
import PlotRimCheck7
import PlotRimCheck14

namespace PlotRimCore

theorem all_chunks (i : ℕ) (hi : i<21) : rimChunk i = sourceChunk i := by
  by_cases h0 : i < 7
  · exact checked0 i (by omega) h0
  by_cases h7 : i < 14
  · exact checked7 i (by omega) h7
  exact checked14 i (by omega) hi

private theorem source_rows : plotEdge = (List.range 21).map (fun i => plotEdge[i]?.getD "") := by
  decide +kernel

private theorem index_rows :
    (List.range 21).flatMap (fun i => List.range' (96*i) (min 96 (1999-96*i))) =
      List.range 1999 := by
  decide +kernel

theorem rim_values : plotRim = (List.range 1999).map valueAt := by
  calc
    _ = plotEdge.flatMap decode := by
      unfold plotRim
      rw [List.map_flatMap]
      rfl
    _ = ((List.range 21).map (fun i => plotEdge[i]?.getD "")).flatMap decode :=
      congrArg (fun l => l.flatMap decode) source_rows
    _ = (List.range 21).flatMap sourceChunk := by rw [List.flatMap_map]; rfl
    _ = (List.range 21).flatMap rimChunk := by
      apply List.flatMap_congr
      intro i hi
      exact (all_chunks i (List.mem_range.mp hi)).symm
    _ = _ := by
      have h := congrArg (List.map valueAt) index_rows
      rw [List.map_flatMap] at h
      exact h

theorem all_rim_cells : Plot.RimMatches := by
  intro r c hr hc edge
  let i := if r=999 then 999+c else r
  have hi : i<1999 := by dsimp [i]; split <;> omega
  change (plotRim[i]?).getD (-2) = mazeValue r c
  rw [rim_values,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  by_cases he : r=999
  · subst r
    have notRight : ¬999+c < 999 := by omega
    simpa [i,valueAt,notRight] using (value_eq (r:=999) (by decide) hc)
  · have he' : c=999 := edge.resolve_left he
    subst c
    have hr' : r<999 := by omega
    simpa [i,he,valueAt,hr'] using (value_eq (c:=999) hr (by decide))

theorem from_black (black : Plot.BlackMatches) : Plot.GridMatches :=
  Plot.from_encoding black all_rim_cells

end PlotRimCore
