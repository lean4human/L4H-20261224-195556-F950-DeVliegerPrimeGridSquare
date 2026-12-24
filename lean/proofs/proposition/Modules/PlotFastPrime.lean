import PlotPrimeLiterals

namespace PlotSegment

def chunk (j : ℕ) : ℕ := (chunks[j]?).getD 0

def CheckedChunks : Prop := ∀ j<123, chunk j = composite (width*j)

def fastPrime (n : ℕ) : Bool :=
  decide (2≤n) && !(chunk (n/width)).testBit (n%width)

theorem fastPrime_spec (checks : CheckedChunks) {n : ℕ} (hn : n<2002002) :
    fastPrime n = true ↔ n.Prime := by
  have wh : 0 < width := by decide
  have idx : n/width<123 := by unfold width; omega
  have off := Nat.mod_lt n wh
  have eq := Nat.div_add_mod n width
  have w := prime_iff (start:=width*(n/width)) off (by simpa [eq] using hn)
  rw [eq] at w
  simp only [fastPrime, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, checks _ idx]
  exact w.symm

end PlotSegment
