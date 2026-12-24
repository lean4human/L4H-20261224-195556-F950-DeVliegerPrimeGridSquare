import Target
import Mathlib.Data.Fintype.Card

namespace Plot

def BlackMatches : Prop := ∀ r c, r < 1000 → c < 1000 →
  (1000*r+c ∈ plotBlack ↔ (mazeLabel r c).Prime)

def RimMatches : Prop := ∀ r c, r < 1000 → c < 1000 → r = 999 ∨ c = 999 →
  (plotRim[if r = 999 then 999+c else r]?).getD (-2) = mazeValue r c

def hood (r c : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range 3).product (Finset.range 3)).filter fun t =>
    1 ≤ r+t.1 ∧ 1 ≤ c+t.2 ∧ t ≠ (1,1) ∧
      1000*(r+t.1-1)+(c+t.2-1) ∈ plotBlack

private theorem mem_hood {r c i j : ℕ} :
    (i,j) ∈ hood r c ↔
      (i<3 ∧ j<3) ∧ 1≤r+i ∧ 1≤c+j ∧ (i,j)≠(1,1) ∧
        1000*(r+i-1)+(c+j-1) ∈ plotBlack := by
  simp only [hood, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range]

private theorem mem_mines {r c i j : ℕ} :
    (i,j) ∈ mazeMines r c ↔
      (i<r+2 ∧ j<c+2) ∧ r≤i+1 ∧ c≤j+1 ∧ (i,j)≠(r,c) ∧ (mazeLabel i j).Prime := by
  simp only [mazeMines, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range]

private theorem hood_card (black : BlackMatches) {r c : ℕ} (hr : r<999) (hc : c<999) :
    (hood r c).card = (mazeMines r c).card := by
  let cell : (ℕ × ℕ) → (ℕ × ℕ) := fun t => (r+t.1-1,c+t.2-1)
  let offset : (ℕ × ℕ) → (ℕ × ℕ) := fun x => (x.1+1-r,x.2+1-c)
  have forward (t : ℕ × ℕ) (ht : t ∈ hood r c) : cell t ∈ mazeMines r c := by
    obtain ⟨i,j⟩ := t
    obtain ⟨⟨hi,hj⟩,ri,cj,ne,hb⟩ := mem_hood.mp ht
    apply mem_mines.mpr
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_,?_⟩
    · intro he
      apply ne
      apply Prod.ext
      · have h := congrArg Prod.fst he
        dsimp at h
        omega
      · have h := congrArg Prod.snd he
        dsimp at h
        omega
    · exact (black _ _ (by omega) (by omega)).mp hb
  have backward (x : ℕ × ℕ) (hx : x ∈ mazeMines r c) : offset x ∈ hood r c := by
    obtain ⟨i,j⟩ := x
    obtain ⟨⟨hi,hj⟩,ri,cj,ne,hp⟩ := mem_mines.mp hx
    apply mem_hood.mpr
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_,?_⟩
    · intro he
      apply ne
      apply Prod.ext
      · have h := congrArg Prod.fst he
        dsimp at h
        omega
      · have h := congrArg Prod.snd he
        dsimp at h
        omega
    · rw [show r+(i+1-r)-1=i by omega, show c+(j+1-c)-1=j by omega]
      exact (black _ _ (by omega) (by omega)).mpr hp
  let e : ↥(hood r c) ≃ ↥(mazeMines r c) := {
    toFun t := ⟨cell t.val,forward t.val t.property⟩
    invFun x := ⟨offset x.val,backward x.val x.property⟩
    left_inv := by
      rintro ⟨⟨i,j⟩,ht⟩
      obtain ⟨_,ri,cj,_,_⟩ := mem_hood.mp ht
      apply Subtype.ext
      exact Prod.ext (by change r+i-1+1-r=i; omega) (by change c+j-1+1-c=j; omega)
    right_inv := by
      rintro ⟨⟨i,j⟩,hx⟩
      obtain ⟨_,ri,cj,_,_⟩ := mem_mines.mp hx
      apply Subtype.ext
      exact Prod.ext (by change r+(i+1-r)-1=i; omega) (by change c+(j+1-c)-1=j; omega)
  }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem interior_from_black (black : BlackMatches) {r c : ℕ} (hr : r<999) (hc : c<999) :
    plotValue r c = mazeValue r c := by
  unfold plotValue mazeValue
  rw [ite_eq_right (show ¬(r=999 ∨ c=999) by omega)]
  have iffPrime := black r c (by omega) (by omega)
  by_cases p : (mazeLabel r c).Prime
  · rw [ite_eq_left (iffPrime.mpr p),ite_eq_left p]
  · rw [ite_eq_right (fun hp => p (iffPrime.mp hp)), ite_eq_right p]
    exact congrArg (fun x : ℕ => (x : ℤ)) (hood_card black hr hc)

def GridMatches : Prop :=
  ∀ r c : ℕ, r < 1000 → c < 1000 → plotValue r c = mazeValue r c

theorem from_encoding (black : BlackMatches) (rim : RimMatches) : Plot.GridMatches := by
  intro r c hr hc
  by_cases edge : r=999 ∨ c=999
  · unfold plotValue
    rw [ite_eq_left edge]
    exact rim r c hr hc edge
  · exact interior_from_black black (by omega) (by omega)

end Plot
