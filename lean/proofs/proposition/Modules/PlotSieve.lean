-- Adapted from the public Huber range proof, GitHub discussion 8011599966.
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

namespace PlotSieve

def stripe (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => let b := stripe s m; b ||| (b <<< (s * 2^m))

theorem stripe_bit (s m i : ℕ) (hs : 0 < s) :
    (stripe s m).testBit i = true ↔ s ∣ i ∧ i < s * 2^m := by
  induction m generalizing i with
  | zero =>
    have hone : (1 : ℕ) = 2^0 := by simp
    rw [stripe,hone,Nat.testBit_two_pow,pow_zero,mul_one,decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hs⟩
    · rintro ⟨d,h⟩
      by_contra e
      exact (not_le_of_gt h) (Nat.le_of_dvd (by omega) d)
  | succ m ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ,← mul_assoc]
    by_cases e : s * 2^m ≤ i
    · have d : s ∣ (i - s * 2^m) ↔ s ∣ i := by
        constructor
        · intro a
          simpa [Nat.sub_add_cancel e] using dvd_add a (dvd_mul_right s (2^m))
        · exact fun a => Nat.dvd_sub a (dvd_mul_right _ _)
      rw [d]
      omega
    · omega

end PlotSieve
