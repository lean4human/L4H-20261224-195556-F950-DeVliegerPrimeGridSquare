import PlotSieve

namespace PlotSegment

def width : ℕ := 16384

def mask : ℕ := 2^width-1

def depth (d : ℕ) :=
  if d < 4 then 13 else if d < 8 then 12 else if d < 16 then 11 else
  if d < 32 then 10 else if d < 64 then 9 else if d < 128 then 8 else
  if d < 256 then 7 else if d < 512 then 6 else if d < 1024 then 5 else 4

theorem depth_sufficient (d : ℕ) (hd : 2≤d) : width ≤ d*2^depth d := by
  unfold width depth
  split_ifs <;> norm_num <;> omega

def first (start d : ℕ) : ℕ := d * max 2 ((start+d-1)/d)

theorem first_ge (start d : ℕ) (hd : 0<d) : start ≤ first start d := by
  have rem := Nat.mod_lt (start+d-1) hd
  have decomp := Nat.div_add_mod (start+d-1) d
  have mono := Nat.mul_le_mul_left d (le_max_right 2 ((start+d-1)/d))
  unfold first
  omega

theorem first_small {start d n : ℕ} (hd : 0<d) (hr : start≤n) (hn : d∣n) (h2 : 2*d≤n) :
    first start d ≤ n := by
  obtain ⟨k,rfl⟩ := hn
  have hk : 2≤k := (Nat.mul_le_mul_left_iff hd).mp (by simpa only [Nat.mul_comm 2 d] using h2)
  have hg : (start+d-1)/d ≤ k := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.mul_comm, Nat.mul_succ]
    omega
  exact Nat.mul_le_mul_left d (max_le hk hg)

def strike (start d : ℕ) : ℕ :=
  (PlotSieve.stripe d (depth d) <<< (first start d-start)) &&& mask

theorem strike_bit {start d i : ℕ} (hd : 2≤d) (hi : i<width) :
    (strike start d).testBit i = true ↔ 2*d≤start+i ∧ d∣start+i := by
  have dpos : 0<d := by omega
  have fst := first_ge start d dpos
  have fdiv : d∣first start d := dvd_mul_right _ _
  have f2 : 2*d≤first start d := by
    have h := Nat.mul_le_mul_left d (le_max_left 2 ((start+d-1)/d))
    simpa only [first, Nat.mul_comm 2 d] using h
  have bm : mask.testBit i = true := by
    unfold mask
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  simp only [strike, Nat.testBit_and, Bool.and_eq_true,bm,and_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq,PlotSieve.stripe_bit _ _ _ dpos]
  constructor
  · rintro ⟨off,dvd,_⟩
    have add : i-(first start d-start)+first start d=start+i := by omega
    rw [←add]
    exact ⟨by omega, dvd_add dvd fdiv⟩
  · rintro ⟨bound,dvd⟩
    have f := first_small dpos (by omega : start≤start+i) dvd bound
    have off : first start d-start≤i := by omega
    have add : i-(first start d-start)=start+i-first start d := by omega
    refine ⟨off,?_,?_⟩
    · rw [add]
      exact Nat.dvd_sub dvd fdiv
    · have max := depth_sufficient d hd
      omega

private theorem testBit_fold_or (values : List ℕ) (acc index : ℕ) :
    (values.foldl (· ||| ·) acc).testBit index = true ↔
      acc.testBit index = true ∨ ∃ v ∈ values, v.testBit index = true := by
  induction values generalizing acc with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,List.mem_cons,
      exists_eq_or_imp,or_assoc]

def composite (start : ℕ) : ℕ :=
  ((List.range' 2 1414).map (strike start)).foldl (· ||| ·) 0

theorem composite_bit {start i : ℕ} (hi : i<width) :
    (composite start).testBit i = true ↔
      ∃ d, 2≤d ∧ d≤1415 ∧ 2*d≤start+i ∧ d∣start+i := by
  unfold composite
  rw [testBit_fold_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_map]
  constructor
  · rintro ⟨v,⟨d,dm,rfl⟩,h⟩
    simp only [List.mem_range'_1] at dm
    obtain ⟨a,b⟩ := (strike_bit dm.1 hi).mp h
    exact ⟨d,dm.1,by omega,a,b⟩
  · rintro ⟨d,lo,hu,a,b⟩
    exact ⟨strike start d,⟨d,List.mem_range'_1.mpr ⟨lo,by omega⟩,rfl⟩,
      (strike_bit lo hi).mpr ⟨a,b⟩⟩

theorem prime_iff {start i : ℕ} (hi : i<width) (hn : start+i<2002002) :
    (start+i).Prime ↔ 2≤start+i ∧ (composite start).testBit i = false := by
  have fact := composite_bit (start:=start) hi
  constructor
  · intro hp
    refine ⟨hp.two_le,?_⟩
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨d,lo,hu,a,b⟩ := fact.mp h
    have dp := (Nat.prime_def_lt.mp hp).2 d (by omega) b
    omega
  · rintro ⟨lo,hf⟩
    by_contra hp
    let d := (start+i).minFac
    have small : d*d≤start+i := by
      simpa only [d,pow_two] using Nat.minFac_sq_le_self (by omega : 0<start+i) hp
    have dprime : d.Prime := Nat.minFac_prime (by omega : start+i ≠ 1)
    have bound : d≤1415 := by nlinarith
    have td := Nat.mul_le_mul_right d dprime.two_le
    have h := fact.mpr ⟨d,dprime.two_le,bound,td.trans small,Nat.minFac_dvd _⟩
    rw [hf] at h
    contradiction

end PlotSegment
