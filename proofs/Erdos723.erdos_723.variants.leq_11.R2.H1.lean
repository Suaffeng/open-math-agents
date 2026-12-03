import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib.Tactic.IntervalCases

/- The only non-prime powers among the possible orders from 2 through 11 are 6 and 10. -/
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n hn hmax
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl (Nat.prime_two.isPrimePow.pow (k := 2) (by decide))
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl (Nat.prime_two.isPrimePow.pow (k := 3) (by decide))
  · exact Or.inl (Nat.prime_three.isPrimePow.pow (k := 2) (by decide))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow
