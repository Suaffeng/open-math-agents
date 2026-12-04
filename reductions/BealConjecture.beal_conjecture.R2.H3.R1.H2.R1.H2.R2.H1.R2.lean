import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
The two curve inputs are from Poonen, Acta Arithmetica 86 (1998), §4,
pp. 197–204.
The first is restricted to reduced ratios whose numerator and denominator
have sum prime to 5.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2

private abbrev phi (x y : ℤ) := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem residue_table : ∀ a b : ZMod 25,
    a^4-a^3*b+a^2*b^2-a*b^3+b^4 = 0 →
    (5 : ZMod 25)*a = 0 ∧ (5 : ZMod 25)*b = 0 := by decide

/-- The valuation of the primitive quartic at five never reaches two. -/
private theorem twentyfive_not_dvd {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs) :
    ¬ (25 : ℤ) ∣ phi x y := by
  intro h
  have hcast : ((phi x y : ℤ) : ZMod 25) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  simp only [phi, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] at hcast
  obtain ⟨hx,hy⟩ := residue_table (x : ZMod 25) (y : ZMod 25) hcast
  have hdiv (a : ℤ) (ha : (5 : ZMod 25)*(a : ZMod 25) = 0) : (5:ℤ) ∣ a := by
    have ha' : ((5*a : ℤ) : ZMod 25) = 0 := by simpa using ha
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha'
    exact ⟨t, by omega⟩
  exact (by decide : Nat.Prime 5).not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp (hdiv x hx)) (Int.natCast_dvd.mp (hdiv y hy)))


private theorem product_identity (x y : ℤ) :
    phi x y = (x+y)*(x^3-2*x^2*y+3*x*y^2-4*y^3)+5*y^4 := by
  dsimp [phi]
  ring

private theorem common_prime {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs)
    {p : ℕ} (hp : p.Prime) (hs : p ∣ (x+y).natAbs) (hq : p ∣ (phi x y).natAbs) : p=5 := by
  have hs' := Int.natCast_dvd.mpr hs
  have hq' := Int.natCast_dvd.mpr hq
  rw [product_identity x y] at hq'
  have h5y : (p:ℤ) ∣ 5*y^4 :=
    (dvd_add_right (dvd_mul_of_dvd_left hs' _)).mp hq'
  have h5n : p ∣ 5*y.natAbs^4 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (5:ℤ).natAbs = 5 by decide]
      using Int.natCast_dvd.mp h5y
  rcases hp.dvd_mul.mp h5n with hp5 | hpy
  · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5
  · have hy := hp.dvd_of_dvd_pow hpy
    have hx : (p:ℤ) ∣ x := by simpa using dvd_sub hs' (Int.natCast_dvd.mpr hy)
    exact (hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hx) hy)).elim

private theorem int_coprime {a b : ℤ} (h : a.natAbs.Coprime b.natAbs) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  exact h.gcd_eq_one

/-- The exact signed factorization required by the two actual Poonen curves.
It includes the zero-sum primitive pair and recovers the signed cube root. -/
private theorem signed_fifth_sum {x y z : ℤ} (hxy : x.natAbs.Coprime y.natAbs)
    (he : x^5+y^5=z^3) :
    ∃ a b : ℤ, ((¬ (5:ℤ) ∣ x+y) ∧ x+y=a^3 ∧ phi x y=b^3 ∧ z=a*b) ∨
      (x+y=25*a^3 ∧ phi x y=5*b^3 ∧ z=5*a*b) := by
  have mult : (x+y)*phi x y=z^3 := by
    calc _ = x^5+y^5 := by dsimp [phi]; ring
         _ = _ := he
  by_cases h5 : (5:ℤ) ∣ x+y
  · have hq : (5:ℤ) ∣ phi x y := by
      rw [product_identity]
      exact dvd_add (dvd_mul_of_dvd_left h5 _) (dvd_mul_right _ _)
    obtain ⟨B,hB⟩ := hq
    have h5B : ¬ (5:ℤ) ∣ B := by
      rintro ⟨k,hk⟩
      exact twentyfive_not_dvd hxy ⟨k,by rw [hB,hk]; ring⟩
    have hcop : IsCoprime (x+y) B := by
      apply int_coprime
      apply Nat.coprime_of_dvd
      intro p hp hs hb
      have hpb : (p:ℤ) ∣ phi x y := by rw [hB]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hb) _
      obtain rfl := common_prime hxy hp hs (Int.natCast_dvd.mp hpb)
      exact h5B (Int.natCast_dvd.mpr hb)
    have h5cop : IsCoprime (5:ℤ) B :=
      (show Prime (5:ℤ) by norm_num).coprime_iff_not_dvd.mpr h5B
    have prod' : (5*(x+y))*B=z^3 := by rw [← mult,hB]; ring
    obtain ⟨⟨c,hc⟩,⟨b,hb⟩⟩ :=
      Int.eq_pow_of_mul_eq_pow_odd (h5cop.mul_left hcop) (by decide : Odd 3) prod'
    have h5c : (5:ℤ) ∣ c := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
      (hc ▸ dvd_mul_right 5 (x+y))
    obtain ⟨a,ha⟩ := h5c
    have hs : x+y=25*a^3 := by rw [ha,mul_pow] at hc; norm_num at hc; omega
    refine ⟨a,b,Or.inr ⟨hs,by rw [hB,hb],?_⟩⟩
    apply (show Odd (3:ℕ) by decide).pow_injective
    change z^3 = (5*a*b)^3
    rw [← prod',hc,ha,hb,mul_pow (5*a) b]
  · have hcop : IsCoprime (x+y) (phi x y) := by
      apply int_coprime
      apply Nat.coprime_of_dvd
      intro p hp hs hq
      obtain rfl := common_prime hxy hp hs hq
      exact h5 (Int.natCast_dvd.mpr hs)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop (by decide : Odd 3) mult
    refine ⟨a,b,Or.inl ⟨h5,ha,hb,?_⟩⟩
    apply (show Odd (3:ℕ) by decide).pow_injective
    change z^3 = (a*b)^3
    rw [← mult,ha,hb,mul_pow]

private theorem poonenPoint {a b c u m : ℚ} (hb : b ≠ 0)
    (hs : a + b = m * u ^ 3) (heq : a ^ 5 + b ^ 5 = c ^ 3) :
    (a / b + 1) * ((a / b) ^ 5 + 1) = m * (u * c / b ^ 2) ^ 3 := by
  calc
    _ = (a + b) * (a ^ 5 + b ^ 5) / b ^ 6 := by field_simp [hb]
    _ = _ := by rw [hs, heq]; field_simp [hb]

private theorem pairCoprime {a b c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 3) : a.natAbs.Coprime b.natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpa hpb
  have ha : (p : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using hpa)
  have hb : (p : ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using hpb)
  have hpc : (p : ℤ) ∣ c ^ 3 := by
    rw [← heq]
    exact dvd_add (dvd_pow ha (by decide)) (dvd_pow hb (by decide))
  have hc : (p : ℤ) ∣ c :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpc
  have hab : p ∣ Int.gcd a b := Int.dvd_gcd ha hb
  have hpcd : p ∣ Int.gcd (Int.gcd a b) c := Int.dvd_gcd (Int.ofNat_dvd.mpr hab) hc
  rw [hgcd] at hpcd
  exact (Nat.Prime.one_lt hp).ne' (Nat.eq_one_of_dvd_one hpcd)

/-- The unramified part of Poonen's curve `C₁`. -/
def H1 : Prop :=
  ∀ a b : ℤ, a.natAbs.Coprime b.natAbs → b ≠ 0 → ¬ (5 : ℤ) ∣ a + b →
    ∀ V : ℚ, let U : ℚ := (a : ℚ) / b
      (U + 1) * (U ^ 5 + 1) = V ^ 3 → U = -1 ∨ U = 0

/-- The affine rational points on Poonen's curve `C₂₅` have `U = -1`. -/
def H2 : Prop :=
  ∀ U V : ℚ, (U + 1) * (U ^ 5 + 1) = 25 * V ^ 3 → U = -1

theorem noNonzeroOfCurves (h1 : H1) (h2 : H2)
    {a b c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (heq : a ^ 5 + b ^ 5 = c ^ 3) :
    False := by
  have hab := pairCoprime hgcd heq
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have heqQ : (a : ℚ) ^ 5 + (b : ℚ) ^ 5 = (c : ℚ) ^ 3 := by exact_mod_cast heq
  have sumNonzero : (a : ℚ) + b ≠ 0 := by
    intro hsum
    have haNeg : (a : ℚ) = -(b : ℚ) := by linarith
    rw [haNeg] at heqQ
    have hcZero : (c : ℚ) ^ 3 = 0 := by linear_combination -heqQ
    exact (pow_ne_zero 3 (by exact_mod_cast hc)) hcZero
  have ratioNotNegOne : (a : ℚ) / b ≠ -1 := by
    intro h
    apply sumNonzero
    have h' := (div_eq_iff hbQ).mp h
    linear_combination h'
  obtain ⟨u, _, hcase⟩ := signed_fifth_sum hab heq
  rcases hcase with ⟨h5, hsum, _, _⟩ | ⟨hsum, _, _⟩
  · have hsumQ : (a : ℚ) + b = 1 * (u : ℚ) ^ 3 := by
      rw [one_mul]
      exact_mod_cast hsum
    have hCurve := poonenPoint hbQ hsumQ heqQ
    rw [one_mul] at hCurve
    rcases h1 a b hab hb h5 _ hCurve with hNeg | hZero
    · exact ratioNotNegOne hNeg
    · apply ha
      have hZero' : (a : ℚ) = 0 := by simpa using (div_eq_iff hbQ).mp hZero
      exact_mod_cast hZero'
  · have hsumQ : (a : ℚ) + b = 25 * (u : ℚ) ^ 3 := by exact_mod_cast hsum
    exact ratioNotNegOne (h2 _ _ (poonenPoint hbQ hsumQ heqQ))

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 a b c hgcd heq
  refine Or.inr (Or.inl ?_)
  by_contra hn
  have ha : a ≠ 0 := fun h => hn (by simp [h])
  have hb : b ≠ 0 := fun h => hn (by simp [h])
  have hc : c ≠ 0 := fun h => hn (by simp [h])
  exact noNonzeroOfCurves h1 h2 (by exact_mod_cast hgcd) ha hb hc heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2
