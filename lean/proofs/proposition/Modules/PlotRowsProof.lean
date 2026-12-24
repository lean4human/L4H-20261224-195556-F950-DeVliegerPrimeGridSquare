import PlotMaskProof
import PlotRimProof

namespace Plot

def RowsChecked : Prop := ∀ j<1000, rowCheck j = true

private def prefixSites (r : ℕ) : List ℕ := (List.range r).flatMap rowSites

private theorem prefix_step (n : ℕ) : prefixSites (n+1) = prefixSites n ++ rowSites n := by
  simp only [prefixSites,List.range_succ,List.flatMap_append,List.flatMap_singleton]

private theorem start_one : rank 0 = 0 := by decide +kernel

private theorem table_length : rank 1000 = 152883 := by decide +kernel

private theorem prefix_rank (checked : RowsChecked) (n : ℕ) (hn : n≤1000) :
    (prefixSites n).length = rank n := by
  induction n with
  | zero => simp [prefixSites,start_one]
  | succ n ih =>
    rw [prefix_step,List.length_append,ih (by omega)]
    exact (row_check_spec (checked n (by omega))).1

private theorem ranges (n : ℕ) :
    (List.range n).flatMap (fun j => List.range' (1000*j) 1000) = List.range (1000*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
    simp only [List.range_eq_range']
    rw [show 1000*(n+1)=1000*n+1000 by omega]
    simpa only [Nat.zero_add] using (List.range'_append_1 (s:=0) (m:=1000*n) (n:=1000))

theorem sites_flat : plotSites = prefixSites 1000 := by
  rw [sites_eq, show (1000000:ℕ)=1000*1000 by decide, ←ranges, List.filter_flatMap]
  rfl

private theorem plotSites_length (checked : RowsChecked) : plotSites.length = 152883 := by
  rw [sites_flat,prefix_rank checked 1000 (by decide), table_length]

private theorem row_at (checked : RowsChecked) {r k : ℕ} (hr : r<1000)
    (hk : k<(rowSites r).length) : plotSites[rank r+k]? = (rowSites r)[k]? := by
  have hj : r<(List.range 1000).length := by simpa using hr
  have he := PlotList.get_flat_at (List.range 1000) rowSites r k hj (by simpa using hk)
  have take : (List.range 1000).take r = List.range r := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j<r
    · rw [List.getElem?_take_of_lt hj,List.getElem?_range (hj.trans hr),List.getElem?_range hj]
    · have h : r≤j := by omega
      rw [List.getElem?_take_eq_none h,List.getElem?_eq_none_iff.mpr (by simpa using h)]
  rw [take, List.getElem_range] at he
  change (prefixSites 1000)[(prefixSites r).length+k]? = _ at he
  rw [prefix_rank checked r hr.le, ←sites_flat] at he
  exact he

private theorem locate_row (checked : RowsChecked) {i : ℕ} (hi : i<plotSites.length) :
    ∃ r k, r<1000 ∧ k<(rowSites r).length ∧ i=rank r+k := by
  have endRank : i<rank 1000 := by rwa [plotSites_length checked,←table_length] at hi
  have has : ∃ r, i<rank (r+1) := ⟨999,endRank⟩
  let r := Nat.find has
  have hr : r≤999 := Nat.find_min' has endRank
  have upper : i<rank (r+1) := Nat.find_spec has
  have lower : rank r≤i := by
    by_contra! fail
    have rp : 0<r := by
      by_contra! z
      have eq : r=0 := by omega
      rw [eq,start_one] at fail
      omega
    apply Nat.find_min has (show r-1<r by omega)
    rwa [show r-1+1=r by omega]
  let k := i-rank r
  have eq : rank r+k=i := by dsimp [k]; omega
  have count := (row_check_spec (checked r (by omega))).1
  exact ⟨r,k,by omega,by omega,eq.symm⟩

theorem paired_from_checks (rows : RowsChecked) (mask : MaskChecked) :
    plotSites.zip plotBits = plotSites.map (fun i => (i,primeMark i)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<plotSites.length
  · obtain ⟨r,k,hr,hk,eq⟩ := locate_row rows hi
    let a := (rowSites r)[k]'hk
    have ha : (rowSites r)[k]? = some a := List.getElem?_eq_getElem hk
    have left : plotSites[i]? = some a := by
      rw [eq,row_at rows hr hk,ha]
    have same := congrArg (fun l : List Bool => l[k]?) (row_check_spec (rows r hr)).2
    rw [List.getElem?_map,List.getElem?_map,ha,List.getElem?_range' hk,
      Option.map_some,Option.map_some] at same
    have sameBit : primeMark a = bitAt i := by simpa only [Nat.one_mul,←eq,Option.some.injEq] using same
    have hb : i < 152886 := (by rwa [plotSites_length rows] at hi : i<152883).trans (by decide)
    have right : plotBits[i]? = some (primeMark a) := by
      rw [bitAt_eq mask hb,sameBit]
    rw [List.getElem?_map,left,Option.map_some]
    exact List.getElem?_zip_eq_some.mpr ⟨left,right⟩
  · have hx : plotSites[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have hz : (plotSites.zip plotBits)[i]? = none := by
      apply List.getElem?_eq_none_iff.mpr
      rw [List.length_zip]
      exact (min_le_left _ _).trans (by omega)
    rw [hz,List.getElem?_map,hx]
    rfl

theorem exact_if_checked (rows : RowsChecked) (mask : MaskChecked)
    (sieve : PlotSegment.CheckedChunks) : Plot.GridMatches := by
  apply PlotRimCore.from_black
  apply paired_bits_imply_black primeMark ?_ (paired_from_checks rows mask)
  intro i hi
  unfold primeMark
  apply PlotSegment.fastPrime_spec sieve
  exact PlotRimCore.label_bound (by omega) (by omega)

end Plot
