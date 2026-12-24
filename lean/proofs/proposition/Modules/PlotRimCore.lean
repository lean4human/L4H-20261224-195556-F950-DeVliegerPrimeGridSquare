import Target
import PlotTrial
import Mathlib.Order.Interval.Finset.Nat

namespace PlotRimCore

def primeFlag (r c : ℕ) : Bool := PlotTrial.flag (mazeLabel r c)

theorem label_bound {r c : ℕ} (hr : r≤1000) (hc : c≤1000) :
    mazeLabel r c < 2002002 := by
  have hmul : (r+c)*(r+c+1) ≤ 2000*2001 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold mazeLabel
  dsimp
  split <;> omega

theorem primeFlag_spec {r c : ℕ} (hr : r≤1000) (hc : c≤1000) :
    primeFlag r c = true ↔ (mazeLabel r c).Prime := by
  exact PlotTrial.flag_spec (label_bound hr hc)

def mines (r c : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (r-1) (r+1)).product (Finset.Icc (c-1) (c+1))).filter fun p =>
    p ≠ (r,c) ∧ primeFlag p.1 p.2 = true

theorem mines_eq {r c : ℕ} (hr : r<1000) (hc : c<1000) :
    mines r c = mazeMines r c := by
  apply Finset.ext
  rintro ⟨i,j⟩
  simp only [mines, mazeMines, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨e,d⟩⟩,ne,p⟩
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,ne,(primeFlag_spec (by omega) (by omega)).mp p⟩
  · rintro ⟨⟨a,b⟩,e,d,ne,p⟩
    exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,ne,
      (primeFlag_spec (by omega) (by omega)).mpr p⟩

def value (r c : ℕ) : ℤ :=
  if primeFlag r c then -1 else ((mines r c).card : ℤ)

theorem value_eq {r c : ℕ} (hr : r<1000) (hc : c<1000) :
    value r c = mazeValue r c := by
  simp only [value,mazeValue,mines_eq hr hc,primeFlag_spec (Nat.le_of_lt hr) (Nat.le_of_lt hc)]

def valueAt (i : ℕ) : ℤ :=
  value (if i<999 then i else 999) (if i<999 then 999 else i-999)

def rimChunk (i : ℕ) : List ℤ :=
  (List.range' (96*i) (min 96 (1999-96*i))).map valueAt

def decode (s : String) : List ℤ :=
  s.toList.map fun ch => if ch = '*' then (-1 : ℤ) else (ch.toNat : ℤ)-48

def sourceChunk (i : ℕ) : List ℤ := decode (plotEdge[i]?.getD "")

end PlotRimCore
