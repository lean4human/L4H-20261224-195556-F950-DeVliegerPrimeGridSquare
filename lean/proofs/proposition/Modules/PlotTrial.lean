import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace PlotTrial

def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n-1)).all (fun d => n % d != 0)

theorem trial_spec (n : ℕ) : trial n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,fun d hlo hhi => h d ⟨hlo,by omega⟩⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,fun d ⟨hlo,hhi⟩ => h d hlo (by omega)⟩

def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
   1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409]

theorem complete_divisors : divisors = (List.range 1416).filter trial := by
  decide +kernel

theorem mem_divisors (d : ℕ) : d ∈ divisors ↔ d < 1416 ∧ d.Prime := by
  simp only [complete_divisors, List.mem_filter, List.mem_range, trial_spec]

def flag (n : ℕ) : Bool :=
  decide (2 ≤ n) && divisors.all (fun d => n == d || n % d != 0)

theorem flag_spec {n : ℕ} (hn : n < 2002002) : flag n = true ↔ n.Prime := by
  simp only [flag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨lo,h⟩
    by_contra hnPrime
    have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnPrime
    have p := Nat.minFac_prime (by omega : n ≠ 1)
    have bound : n.minFac < 1416 := by
      by_contra! fail
      have big := Nat.mul_le_mul fail fail
      nlinarith only [big,small,hn]
    have proper : n.minFac ≠ n := by
      intro eq
      rw [eq] at small
      nlinarith only [lo,small,show 0 ≤ n*(n-2) by positivity]
    exact (h n.minFac ((mem_divisors _).mpr ⟨bound,p⟩)).elim
      (fun eq => proper eq.symm) (fun d => d (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))
  · intro p
    refine ⟨p.two_le,fun d dm => ?_⟩
    by_cases eq : n=d
    · exact Or.inl eq
    · right
      intro hd
      rcases (Nat.dvd_prime p).mp (Nat.dvd_of_mod_eq_zero hd) with h | h
      · exact (not_lt_of_ge ((mem_divisors d).mp dm).2.two_le) (by omega)
      · exact eq h.symm

end PlotTrial
