import PlotTransfer
import Mathlib.Data.Nat.Prime.Basic

namespace Plot

def smallDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

def wheel (i : ℕ) : Bool :=
  let n := mazeLabel (i/1000) (i%1000)
  smallDivisors.all fun p => n == p || n % p != 0

theorem sites_eq : plotSites = (List.range 1000000).filter wheel := rfl

theorem prime_passes_wheel {i : ℕ} (prime : (mazeLabel (i/1000) (i%1000)).Prime) :
    wheel i = true := by
  let n := mazeLabel (i/1000) (i%1000)
  apply List.all_eq_true.mpr
  intro p hp
  have notOne : p ≠ 1 := by
    intro eq
    subst p
    exact (show ¬(1 : ℕ) ∈ smallDivisors by decide) hp
  change (n == p || n % p != 0) = true
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases eq : n = p
  · exact Or.inl eq
  · right
    intro h
    have pp := (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h)
    exact pp.elim notOne (fun he => eq he.symm)

private theorem pixel_index {r c : ℕ} (hc : c<1000) :
    (1000*r+c)/1000 = r ∧ (1000*r+c)%1000 = c := by omega

theorem paired_bits_imply_black (mark : ℕ → Bool)
    (correct : ∀ i<1000000, mark i = true ↔ (mazeLabel (i/1000) (i%1000)).Prime)
    (paired : plotSites.zip plotBits = plotSites.map (fun i => (i,mark i))) : BlackMatches := by
  intro r c hr hc
  let i := 1000*r+c
  have hi : i < 1000000 := by dsimp [i]; omega
  have eq := pixel_index (r:=r) hc
  have half : mark i = true ↔ (mazeLabel r c).Prime := by
    exact (correct i hi).trans (by dsimp [i]; rw [eq.1,eq.2])
  change i ∈ plotBlack ↔ _
  unfold plotBlack
  rw [paired,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,v⟩,hj,resp⟩
    obtain ⟨q,_,h⟩ := List.mem_map.mp hj
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    by_cases hv : mark q = true
    · simp [hv] at resp
      subst q
      exact half.mp hv
    · simp [hv] at resp
  · intro hp
    have hm := half.mpr hp
    have pass : wheel i = true := prime_passes_wheel ((correct i hi).mp hm)
    have mem : i ∈ plotSites := by
      rw [sites_eq,List.mem_filter,List.mem_range]
      exact ⟨hi,pass⟩
    exact ⟨(i,mark i), List.mem_map.mpr ⟨i,mem,rfl⟩,by simp [hm]⟩

end Plot
