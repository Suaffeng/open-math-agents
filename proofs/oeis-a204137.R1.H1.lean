import OMAReductions.R_oeis_a204137_R1

/-!
The greedy prime row can always be extended. Above a suitable bound the new
antidiagonal is a prime minus the successive partial sums of the old edge.
-/

namespace A204137.Extension

open Finset OMA.S_oeis_a204137 OMA.R_oeis_a204137_R1
open scoped BigOperators

private def entry (L : List ℕ) (r c : ℕ) : ℕ :=
  tab (fun i => L.getD i 0) r c

private theorem tab_agrees_before (R S : ℕ → ℕ) (bound : ℕ)
    (h : ∀ i < bound, R i = S i) (r c : ℕ) (hrc : r + c < bound) :
    tab R r c = tab S r c := by
  induction r generalizing c with
  | zero => exact h c (by omega)
  | succ r ih =>
    simp only [tab, ih c (by omega), ih (c + 1) (by omega)]

private theorem old_entry (L : List ℕ) (p r c : ℕ) (h : r + c < L.length) :
    entry (L ++ [p]) r c = entry L r c :=
  tab_agrees_before _ _ L.length (fun i hi => List.getD_append L [p] 0 i hi) r c h

private def offset (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => offset L r + entry L r (L.length - (r + 1))

private theorem offset_strict (L : List ℕ) (hL : Valid L) :
    StrictMonoOn (offset L) (Set.Iic L.length) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro r hr
  change offset L r < offset L r + entry L r (L.length - (r + 1))
  have hpos : 0 < entry L r (L.length - (r + 1)) :=
    (hL.1 r (L.length - (r + 1)) (by omega)).1
  omega

private theorem new_entry (L : List ℕ) (p : ℕ)
    (hbound : ∀ r ≤ L.length, offset L r ≤ p) (r : ℕ) (hr : r ≤ L.length) :
    entry (L ++ [p]) r (L.length - r) = p - offset L r := by
  induction r with
  | zero =>
    change (L ++ [p]).getD L.length 0 = p
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  | succ r ih =>
    have hnext : offset L r + entry L r (L.length - (r + 1)) ≤ p := hbound _ hr
    have hcol : L.length - (r + 1) + 1 = L.length - r := by omega
    have hle : entry L r (L.length - (r + 1)) ≤ p - offset L r := by omega
    change Int.natAbs ((entry (L ++ [p]) r (L.length - (r + 1)) : ℤ) -
        (entry (L ++ [p]) r (L.length - (r + 1) + 1) : ℤ)) =
      p - (offset L r + entry L r (L.length - (r + 1)))
    rw [old_entry L p r (L.length - (r + 1)) (by omega), hcol, ih (by omega)]
    rw [Int.natAbs_natCast_sub_natCast_of_le hle]
    omega

private theorem valid_extension (L : List ℕ) (hL : Valid L)
    (hsize : 0 < L.length) (hlast : 3 ≤ L.getD (L.length - 1) 0) :
    ∃ p : ℕ, p.Prime ∧ Valid (L ++ [p]) := by
  let bound := (range L.length).sup (fun r => (range L.length).sup (entry L r))
  have holdBound (r c : ℕ) (h : r + c < L.length) : entry L r c ≤ bound :=
    (le_sup (s := range L.length) (f := entry L r)
      (mem_range.mpr (by omega : c < L.length))).trans
      (le_sup (s := range L.length) (f := fun j => (range L.length).sup (entry L j))
        (mem_range.mpr (by omega : r < L.length)))
  have hstrict := offset_strict L hL
  have htop (r : ℕ) (hr : r ≤ L.length) : offset L r ≤ offset L L.length :=
    hstrict.monotoneOn hr (show L.length ∈ Set.Iic L.length from Nat.le_refl _) hr
  have hoffsetLower (r : ℕ) (hr : r ≤ L.length) (hpos : 0 < r) : 3 ≤ offset L r := by
    have hfirst : 3 ≤ offset L 1 := by
      change 3 ≤ 0 + L.getD (L.length - 1) 0
      omega
    exact hfirst.trans (hstrict.monotoneOn (by omega : 1 ≤ L.length) hr (by omega))
  let modulus := ∏ r ∈ range L.length, (offset L (r + 1) - 1)
  have hmodulus : 0 < modulus := by
    apply Finset.prod_pos
    intro r hr
    have hr' : r + 1 ≤ L.length := Nat.succ_le_of_lt (mem_range.mp hr)
    have := hoffsetLower (r + 1) hr' (by omega)
    omega
  obtain ⟨p, hp, hpBig, hpMod⟩ :=
    Nat.exists_prime_gt_modEq_one (2 * offset L L.length + bound) hmodulus.ne'
  have hoffsetLe (r : ℕ) (hr : r ≤ L.length) : offset L r ≤ p := by
    have := htop r hr
    omega
  have hnewBig (r : ℕ) (hr : r ≤ L.length) : bound < p - offset L r := by
    have := htop r hr
    omega
  have hcomposite (r : ℕ) (hr : r ≤ L.length) (hpos : 0 < r) :
      ¬ (p - offset L r).Prime := by
    have hfactor : offset L r - 1 ∣ modulus := by
      have hmem : r - 1 ∈ range L.length := mem_range.mpr (by omega)
      have hadd : r - 1 + 1 = r := by omega
      simpa only [hadd] using
        (Finset.dvd_prod_of_mem (fun j => offset L (j + 1) - 1) hmem)
    have hdiv : offset L r - 1 ∣ p - 1 :=
      (Nat.modEq_iff_dvd' (show 1 ≤ p by have := hp.two_le; omega)).mp
        (hpMod.symm.of_dvd hfactor)
    have heq : p - 1 - (offset L r - 1) = p - offset L r := by
      have := hoffsetLower r hr hpos
      omega
    have hdvd : offset L r - 1 ∣ p - offset L r := by
      rw [← heq]
      exact Nat.dvd_sub hdiv dvd_rfl
    intro hprime
    have hlow := hoffsetLower r hr hpos
    have hhigh := htop r hr
    rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega
  refine ⟨p, hp, ?_⟩
  constructor
  · intro r c h
    have hrc : r + c ≤ L.length := by simpa only [List.length_append, List.length_singleton,
      Nat.lt_succ_iff] using h
    by_cases hold : r + c < L.length
    · change 0 < entry (L ++ [p]) r c ∧ ((entry (L ++ [p]) r c).Prime ↔ r = 0)
      rw [old_entry L p r c hold]
      exact hL.1 r c hold
    · have hr : r ≤ L.length := by omega
      have hc : c = L.length - r := by omega
      change 0 < entry (L ++ [p]) r c ∧ ((entry (L ++ [p]) r c).Prime ↔ r = 0)
      rw [hc, new_entry L p hoffsetLe r hr]
      refine ⟨(Nat.zero_le bound).trans_lt (hnewBig r hr), ?_⟩
      constructor
      · intro hprime
        by_contra hn
        exact hcomposite r hr (by omega) hprime
      · rintro rfl
        simpa only [offset, Nat.sub_zero] using hp
  · intro r c r' c' h h' heq
    have hrc : r + c ≤ L.length := by simpa only [List.length_append, List.length_singleton,
      Nat.lt_succ_iff] using h
    have hrc' : r' + c' ≤ L.length := by simpa only [List.length_append, List.length_singleton,
      Nat.lt_succ_iff] using h'
    have hr : r ≤ L.length := by omega
    have hr' : r' ≤ L.length := by omega
    change entry (L ++ [p]) r c = entry (L ++ [p]) r' c' at heq
    by_cases hold : r + c < L.length
    · rw [old_entry L p r c hold] at heq
      by_cases hold' : r' + c' < L.length
      · rw [old_entry L p r' c' hold'] at heq
        exact hL.2 r c r' c' hold hold' heq
      · have hc' : c' = L.length - r' := by omega
        rw [hc', new_entry L p hoffsetLe r' hr'] at heq
        have := holdBound r c hold
        have := hnewBig r' hr'
        omega
    · have hc : c = L.length - r := by omega
      rw [hc, new_entry L p hoffsetLe r hr] at heq
      by_cases hold' : r' + c' < L.length
      · rw [old_entry L p r' c' hold'] at heq
        have := hnewBig r hr
        have := holdBound r' c' hold'
        omega
      · have hc' : c' = L.length - r' := by omega
        rw [hc', new_entry L p hoffsetLe r' hr'] at heq
        have hoff := hoffsetLe r hr
        have hoff' := hoffsetLe r' hr'
        have hrr : r = r' := hstrict.injOn hr hr' (by omega)
        exact ⟨hrr, by omega⟩

private theorem valid_two_three : Valid [2, 3] := by
  have indices (r c : ℕ) (h : r + c < 2) :
      (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) := by omega
  constructor
  · intro r c h
    change r + c < 2 at h
    rcases indices r c h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r c r' c' h h' heq
    change r + c < 2 at h
    change r' + c' < 2 at h'
    rcases indices r c h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases indices r' c' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | decide | (revert heq; decide)

private theorem valid_two : Valid [2] := by
  constructor
  · intro r c h
    change r + c < 1 at h
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    subst r
    subst c
    decide
  · intro r c r' c' h h' _
    change r + c < 1 at h
    change r' + c' < 1 at h'
    exact ⟨by omega, by omega⟩

private theorem rowList_one : rowList 1 = [2] := by
  let candidates := {p : ℕ | p.Prime ∧ Valid ([] ++ [p])}
  have hmember : 2 ∈ candidates := ⟨Nat.prime_two, valid_two⟩
  have hmin : sInf candidates = 2 := le_antisymm (Nat.sInf_le hmember)
    ((Nat.sInf_mem ⟨2, hmember⟩).1.two_le)
  change [sInf candidates] = [2]
  rw [hmin]

private theorem rowList_head (n : ℕ) (hn : 0 < n) : (rowList n).getD 0 0 = 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      rw [rowList_one]
      rfl
    · rw [rowList, List.getD_append _ _ _ _ (by rw [rowList_length]; omega)]
      exact ih (by omega)

theorem extend_greedy : H1 := by
  intro n
  induction n with
  | zero => exact ⟨2, Nat.prime_two, valid_two⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [rowList_one]
      exact ⟨3, Nat.prime_three, valid_two_three⟩
    · obtain ⟨p, hp, hvalid⟩ := ih
      have hnonempty : {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])}.Nonempty :=
        ⟨p, hp, hvalid⟩
      have hrow : Valid (rowList (n + 1)) := by
        rw [rowList]
        exact (Nat.sInf_mem hnonempty).2
      let L := rowList (n + 1)
      have hL : Valid L := hrow
      have hsize : L.length = n + 1 := rowList_length _
      have hlastPrime : (L.getD (L.length - 1) 0).Prime :=
        (hL.1 0 (L.length - 1) (by omega)).2.mpr rfl
      have hlastNe : L.getD (L.length - 1) 0 ≠ 2 := by
        intro heq
        have hhead := rowList_head (n + 1) (by omega)
        have he : entry L 0 0 = entry L 0 (L.length - 1) := by
          change L.getD 0 0 = L.getD (L.length - 1) 0
          exact hhead.trans heq.symm
        have hi := (hL.2 0 0 0 (L.length - 1) (by omega) (by omega) he).2
        omega
      exact valid_extension L hL (by omega) (by have := hlastPrime.two_le; omega)

end A204137.Extension

theorem OMA.solution : OMA.R_oeis_a204137_R1.H1 :=
  A204137.Extension.extend_greedy
