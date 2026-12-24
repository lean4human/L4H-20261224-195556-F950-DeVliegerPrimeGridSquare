import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.BinaryRec

namespace PlotList

theorem take_as_map {α : Type*} [Inhabited α] (l : List α) (n : ℕ) (hn : n≤l.length) :
    l.take n = (List.range n).map (fun i => l[i]?.getD default) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i<n
  · rw [List.getElem?_take_of_lt h, List.getElem?_map,List.getElem?_range h,Option.map_some]
    have hi : i < l.length := Nat.lt_of_lt_of_le h hn
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
  · have hn' : n≤i := by omega
    rw [List.getElem?_take_eq_none hn', List.getElem?_map,
      List.getElem?_eq_none_iff.mpr (by simpa using hn')]
    rfl

theorem flat_prefix_length {α β : Type*} [Inhabited α] (l : List α) (f : α→List β)
    (n w : ℕ) (hn : n≤l.length) (hw : ∀ i<n, (f (l[i]?.getD default)).length=w) :
    ((l.take n).flatMap f).length = w*n := by
  rw [List.length_flatMap,take_as_map l n hn,List.map_map]
  have lengths : (List.range n).map ((fun a => (f a).length) ∘ fun i => l[i]?.getD default) =
      (List.range n).map (fun _ => w) := by
    apply List.map_congr_left
    intro i hi
    exact hw i (List.mem_range.mp hi)
  rw [lengths]
  simp [Nat.mul_comm]

theorem get_flat_at {α β : Type*} (l : List α) (f : α→List β) (j k : ℕ)
    (hj : j<l.length) (hk : k<(f l[j]).length) :
    (l.flatMap f)[((l.take j).flatMap f).length+k]? = (f l[j])[k]? := by
  have split : l.flatMap f = (l.take j).flatMap f ++ (l.drop j).flatMap f := by
    rw [←List.flatMap_append,List.take_append_drop]
  rw [split, List.getElem?_append_right (by omega),
    show ((l.take j).flatMap f).length+k-((l.take j).flatMap f).length=k by omega,
    List.drop_eq_getElem_cons hj,List.flatMap_cons,List.getElem?_append_left hk]

def pack : List Bool → ℕ
  | [] => 0
  | b::bs => Nat.bit b (pack bs)

theorem pack_spec (l : List Bool) (i : ℕ) : (pack l).testBit i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons b bs ih =>
    cases i with
    | zero => simp [pack]
    | succ i =>
      have eq : (Nat.bit b (pack bs)).testBit (i+1) = (pack bs).testBit i := by
        have h := Nat.testBit_shiftRight (i := 1) (j := i) (Nat.bit b (pack bs))
        rw [Nat.bit_shiftRight_one, Nat.add_comm 1 i] at h
        exact h.symm
      simpa only [pack,List.getElem?_cons_succ,eq] using ih i

end PlotList
