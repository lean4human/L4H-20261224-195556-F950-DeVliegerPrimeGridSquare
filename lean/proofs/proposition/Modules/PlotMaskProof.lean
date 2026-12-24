import PlotPacked
import PlotList

namespace Plot

def decodeChar (c : Char) : List Bool :=
  let n := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.idxOf c
  (List.range 6).map fun j => n.testBit j

def decodeChunk (s : String) : List Bool := s.toList.flatMap decodeChar

def chunkBits (j : ℕ) : List Bool := decodeChunk (plotMask[j]?.getD "")

def chunkWidth (j : ℕ) : ℕ := min 576 (152886-576*j)

def maskCheck (j : ℕ) : Bool :=
  ((packedChunks[j]?.getD 0) == PlotList.pack (chunkBits j)) &&
    ((chunkBits j).length == chunkWidth j)

theorem mask_check_spec {j : ℕ} (h : maskCheck j = true) :
    packedChunks[j]?.getD 0 = PlotList.pack (chunkBits j) ∧
      (chunkBits j).length = chunkWidth j := by
  simpa only [maskCheck,Bool.and_eq_true,beq_iff_eq] using h

def MaskChecked : Prop := ∀ j<266, maskCheck j = true

private theorem mask_length : plotMask.length = 266 := by decide +kernel

private theorem bits_flat : plotBits = plotMask.flatMap decodeChunk := by
  unfold plotBits
  rw [List.flatMap_assoc]
  rfl

theorem bitAt_eq (checked : MaskChecked) {i : ℕ} (hi : i<152886) :
    plotBits[i]? = some (bitAt i) := by
  let j := i/576
  let k := i%576
  have index : 576*j+k=i := Nat.div_add_mod i 576
  have jlt : j<266 := by dsimp [j]; omega
  have jm : j<plotMask.length := by rwa [mask_length]
  have before (a : ℕ) (ha : a<j) : (chunkBits a).length = 576 := by
    have h := (mask_check_spec (checked a (ha.trans jlt))).2
    unfold chunkWidth at h
    rw [min_eq_left (by omega)] at h
    exact h
  have lengthBefore : ((plotMask.take j).flatMap decodeChunk).length = 576*j :=
    PlotList.flat_prefix_length plotMask decodeChunk j 576 jm.le before
  have size : (chunkBits j).length = chunkWidth j := (mask_check_spec (checked j jlt)).2
  have kl : k<(chunkBits j).length := by
    have hk : k<576 := Nat.mod_lt _ (by decide)
    rw [size,chunkWidth]
    omega
  have same : chunkBits j = decodeChunk plotMask[j] := by
    rw [chunkBits,List.getElem?_eq_getElem jm,Option.getD_some]
  have hb : bitAt i = ((chunkBits j)[k]?).getD false := by
    change (packedChunks[j]?.getD 0).testBit k = _
    rw [(mask_check_spec (checked j jlt)).1, PlotList.pack_spec]
  have he := PlotList.get_flat_at plotMask decodeChunk j k jm (by rwa [←same])
  rw [lengthBefore,index] at he
  rw [bits_flat,he,←same,hb,List.getElem?_eq_getElem kl,Option.getD_some]

end Plot
