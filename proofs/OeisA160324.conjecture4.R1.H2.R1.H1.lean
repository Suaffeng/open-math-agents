import OMAReductions.R_OeisA160324_conjecture4_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
The sum of three consecutive polygonal numbers for a fixed triple is affine
in d. The table gives two triples over each interval of d. Three inequalities
at the endpoints show that their intervals of admissible remainders cover
every target d * q + t with 0 ≤ t < d.
-/

namespace OMA.OeisA160324Finite

private abbrev Triple := ℕ × ℕ × ℕ

private def triangle (x : ℕ) : ℕ := x * (x - 1) / 2

private def slope (w : Triple) : ℕ :=
  triangle w.1 + triangle w.2.1 + triangle w.2.2

private def offset (w : Triple) : ℕ :=
  w.1 + w.2.1 + w.2.2 + triangle w.2.1 + 2 * triangle w.2.2

private def tripleValue (d : ℕ) (w : Triple) : ℕ := slope w * d + offset w

private theorem tripleValue_eq (d : ℕ) (w : Triple) :
    tripleValue d w = OeisA160324.polygonalNumber (d + 2) w.1 +
      OeisA160324.polygonalNumber (d + 3) w.2.1 +
      OeisA160324.polygonalNumber (d + 4) w.2.2 := by
  rcases w with ⟨x, y, z⟩
  have h2 : d + 2 - 2 = d := by omega
  have h3 : d + 3 - 2 = d + 1 := by omega
  have h4 : d + 4 - 2 = d + 2 := by omega
  simp only [OeisA160324.polygonalNumber, h2, h3, h4]
  change (triangle x + triangle y + triangle z) * d +
      (x + y + z + triangle y + 2 * triangle z) =
    d * triangle x + x + ((d + 1) * triangle y + y) + ((d + 2) * triangle z + z)
  ring

private theorem mulSplit (a lo d : ℕ) (hl : lo ≤ d) :
    a * d = a * lo + a * (d - lo) := by
  rw [← Nat.mul_add, show lo + (d - lo) = d by omega]

private theorem affine {a b c e lo hi d : ℕ} (hl : lo ≤ d) (hu : d ≤ hi)
    (hlo : a * lo + b ≤ c * lo + e) (hhi : a * hi + b ≤ c * hi + e) :
    a * d + b ≤ c * d + e := by
  rcases le_total a c with h | h
  · have hs := Nat.mul_le_mul_right (d - lo) h
    have ha := mulSplit a lo d hl
    have hc := mulSplit c lo d hl
    omega
  · have hs := Nat.mul_le_mul_right (hi - d) h
    have ha := mulSplit a d hi hu
    have hc := mulSplit c d hi hu
    omega

private abbrev bounded (q : ℕ) (w : Triple) : Prop :=
  w.1 < q + 2 ∧ w.2.1 < q + 2 ∧ w.2.2 < q + 2

private abbrev meets (q d : ℕ) (a b : Triple) : Prop :=
  (slope a * d + offset a ≤ q * d + 0) ∧
  (slope b * d + (offset b + 1) ≤ (slope a + 1) * d + offset a) ∧
  (q * d + 1 ≤ slope b * d + offset b)

private def covered (q d : ℕ) : Prop :=
  ∀ t : ℕ, t < d → ∃ w : Triple, bounded q w ∧
    tripleValue d w ≤ d * q + t ∧ d * q + t ≤ tripleValue d w + (d - 2)

private theorem pairCovers (q d lo hi : ℕ) (a b : Triple) (hd : 3 ≤ d)
    (hl : lo ≤ d) (hu : d ≤ hi) (ha : bounded q a) (hb : bounded q b)
    (hlo : meets q lo a b) (hhi : meets q hi a b) : covered q d := by
  have h : meets q d a b :=
    ⟨affine hl hu hlo.1 hhi.1, affine hl hu hlo.2.1 hhi.2.1,
      affine hl hu hlo.2.2 hhi.2.2⟩
  have hfirst : tripleValue d a ≤ d * q := by
    simpa only [tripleValue, Nat.add_zero, Nat.mul_comm q d] using h.1
  have hbridge : tripleValue d b + 1 ≤ tripleValue d a + d := by
    have hm := h.2.1
    rw [Nat.add_mul, one_mul] at hm
    simp only [tripleValue]
    omega
  have hlast : d * q + 1 ≤ tripleValue d b := by
    simpa only [tripleValue, Nat.mul_comm q d] using h.2.2
  intro t ht
  by_cases hcut : d * q + t ≤ tripleValue d a + (d - 2)
  · exact ⟨a, ha, by omega, hcut⟩
  · exact ⟨b, hb, by omega, by omega⟩

private structure Interval where
  last : ℕ
  left : Triple
  right : Triple

private abbrev intervalValid (q lo : ℕ) (r : Interval) : Prop :=
  lo ≤ r.last ∧ bounded q r.left ∧ bounded q r.right ∧
    meets q lo r.left r.right ∧ meets q r.last r.left r.right

private def verified (q maxD lo : ℕ) : List Interval → Bool
  | [] => decide (maxD < lo)
  | r :: rs => decide (intervalValid q lo r) && verified q maxD (r.last + 1) rs

private theorem ofVerified (q maxD : ℕ) (rs : List Interval) :
    ∀ lo, verified q maxD lo rs = true → ∀ d, lo ≤ d → d ≤ maxD → 3 ≤ d → covered q d := by
  induction rs with
  | nil =>
    intro lo h d hdlo hdhi _
    have hdone : decide (maxD < lo) = true := h
    have hh := of_decide_eq_true hdone
    omega
  | cons r rs ih =>
    intro lo h d hdlo hdhi hd
    have hp : (decide (intervalValid q lo r) && verified q maxD (r.last + 1) rs) = true := h
    obtain ⟨hr, hrs⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨_, hA, hB, hI, hJ⟩ := of_decide_eq_true hr
    by_cases hcase : d ≤ r.last
    · exact pairCovers q d lo r.last r.left r.right hd hdlo hcase hA hB hI hJ
    · exact ih (r.last + 1) hrs d (by omega) hdhi hd

private def rows_2 : List Interval := [
  ⟨4, ⟨0, 2, 0⟩, ⟨0, 1, 2⟩⟩,
  ⟨5, ⟨2, 0, 0⟩, ⟨1, 1, 2⟩⟩]

private theorem level_2 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 6) :
    covered 2 d := by
  exact ofVerified 2 5 rows_2 3 (by decide) d hlo (by omega) hlo

private def rows_3 : List Interval := [
  ⟨4, ⟨1, 1, 2⟩, ⟨2, 2, 0⟩⟩,
  ⟨8, ⟨2, 2, 0⟩, ⟨3, 0, 1⟩⟩]

private theorem level_3 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 9) :
    covered 3 d := by
  exact ofVerified 3 8 rows_3 3 (by decide) d hlo (by omega) hlo

private def rows_4 : List Interval := [
  ⟨4, ⟨3, 0, 0⟩, ⟨3, 1, 1⟩⟩,
  ⟨8, ⟨3, 1, 1⟩, ⟨0, 0, 3⟩⟩,
  ⟨11, ⟨1, 3, 1⟩, ⟨3, 2, 0⟩⟩]

private theorem level_4 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 12) :
    covered 4 d := by
  exact ofVerified 4 11 rows_4 3 (by decide) d hlo (by omega) hlo

private def rows_5 : List Interval := [
  ⟨3, ⟨3, 1, 1⟩, ⟨0, 3, 1⟩⟩,
  ⟨6, ⟨1, 3, 1⟩, ⟨3, 0, 2⟩⟩,
  ⟨12, ⟨3, 0, 2⟩, ⟨1, 2, 3⟩⟩,
  ⟨14, ⟨1, 3, 2⟩, ⟨3, 2, 2⟩⟩]

private theorem level_5 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 15) :
    covered 5 d := by
  exact ofVerified 5 14 rows_5 3 (by decide) d hlo (by omega) hlo

private def rows_6 : List Interval := [
  ⟨3, ⟨3, 2, 0⟩, ⟨3, 0, 2⟩⟩,
  ⟨5, ⟨2, 3, 0⟩, ⟨1, 3, 2⟩⟩,
  ⟨9, ⟨1, 3, 2⟩, ⟨3, 2, 2⟩⟩,
  ⟨17, ⟨3, 2, 2⟩, ⟨4, 1, 1⟩⟩]

private theorem level_6 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 18) :
    covered 6 d := by
  exact ofVerified 6 17 rows_6 3 (by decide) d hlo (by omega) hlo

private def rows_7 : List Interval := [
  ⟨3, ⟨2, 3, 1⟩, ⟨4, 0, 1⟩⟩,
  ⟨5, ⟨4, 0, 0⟩, ⟨4, 1, 1⟩⟩,
  ⟨10, ⟨4, 1, 1⟩, ⟨0, 4, 1⟩⟩,
  ⟨20, ⟨3, 3, 0⟩, ⟨4, 2, 0⟩⟩]

private theorem level_7 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 21) :
    covered 7 d := by
  exact ofVerified 7 20 rows_7 3 (by decide) d hlo (by omega) hlo

private def rows_8 : List Interval := [
  ⟨3, ⟨4, 1, 1⟩, ⟨3, 2, 2⟩⟩,
  ⟨5, ⟨2, 3, 2⟩, ⟨0, 4, 1⟩⟩,
  ⟨8, ⟨1, 4, 1⟩, ⟨4, 1, 2⟩⟩,
  ⟨16, ⟨4, 1, 2⟩, ⟨2, 3, 3⟩⟩,
  ⟨23, ⟨2, 4, 1⟩, ⟨4, 2, 2⟩⟩]

private theorem level_8 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 24) :
    covered 8 d := by
  exact ofVerified 8 23 rows_8 3 (by decide) d hlo (by omega) hlo

private def rows_9 : List Interval := [
  ⟨3, ⟨3, 3, 0⟩, ⟨4, 2, 0⟩⟩,
  ⟨4, ⟨4, 2, 0⟩, ⟨4, 1, 2⟩⟩,
  ⟨6, ⟨4, 1, 2⟩, ⟨2, 4, 1⟩⟩,
  ⟨10, ⟨2, 4, 1⟩, ⟨4, 2, 2⟩⟩,
  ⟨26, ⟨4, 2, 2⟩, ⟨4, 3, 0⟩⟩]

private theorem level_9 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 27) :
    covered 9 d := by
  exact ofVerified 9 26 rows_9 3 (by decide) d hlo (by omega) hlo

private def rows_10 : List Interval := [
  ⟨3, ⟨4, 1, 2⟩, ⟨3, 1, 3⟩⟩,
  ⟨5, ⟨2, 4, 0⟩, ⟨4, 2, 2⟩⟩,
  ⟨9, ⟨4, 2, 2⟩, ⟨4, 3, 0⟩⟩,
  ⟨29, ⟨4, 3, 0⟩, ⟨5, 1, 1⟩⟩]

private theorem level_10 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 30) :
    covered 10 d := by
  exact ofVerified 10 29 rows_10 3 (by decide) d hlo (by omega) hlo

private def rows_11 : List Interval := [
  ⟨3, ⟨2, 4, 0⟩, ⟨5, 0, 0⟩⟩,
  ⟨4, ⟨4, 2, 2⟩, ⟨5, 0, 1⟩⟩,
  ⟨6, ⟨5, 0, 0⟩, ⟨5, 1, 1⟩⟩,
  ⟨9, ⟨5, 1, 1⟩, ⟨1, 4, 3⟩⟩,
  ⟨16, ⟨3, 3, 3⟩, ⟨1, 5, 1⟩⟩,
  ⟨32, ⟨4, 3, 2⟩, ⟨5, 2, 0⟩⟩]

private theorem level_11 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 33) :
    covered 11 d := by
  exact ofVerified 11 32 rows_11 3 (by decide) d hlo (by omega) hlo

private def rows_12 : List Interval := [
  ⟨3, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩⟩,
  ⟨4, ⟨5, 1, 1⟩, ⟨3, 4, 1⟩⟩,
  ⟨5, ⟨5, 1, 1⟩, ⟨2, 2, 4⟩⟩,
  ⟨8, ⟨3, 3, 3⟩, ⟨5, 0, 2⟩⟩,
  ⟨16, ⟨5, 0, 2⟩, ⟨2, 5, 0⟩⟩,
  ⟨35, ⟨2, 5, 0⟩, ⟨5, 2, 2⟩⟩]

private theorem level_12 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 36) :
    covered 12 d := by
  exact ofVerified 12 35 rows_12 3 (by decide) d hlo (by omega) hlo

private def rows_13 : List Interval := [
  ⟨3, ⟨4, 3, 1⟩, ⟨3, 4, 0⟩⟩,
  ⟨4, ⟨5, 2, 0⟩, ⟨5, 1, 2⟩⟩,
  ⟨5, ⟨5, 2, 0⟩, ⟨1, 5, 1⟩⟩,
  ⟨7, ⟨1, 5, 1⟩, ⟨3, 2, 4⟩⟩,
  ⟨11, ⟨2, 3, 4⟩, ⟨5, 2, 2⟩⟩,
  ⟨38, ⟨5, 2, 2⟩, ⟨5, 3, 0⟩⟩]

private theorem level_13 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 39) :
    covered 13 d := by
  exact ofVerified 13 38 rows_13 3 (by decide) d hlo (by omega) hlo

private def rows_14 : List Interval := [
  ⟨3, ⟨5, 2, 0⟩, ⟨5, 1, 2⟩⟩,
  ⟨4, ⟨5, 1, 2⟩, ⟨1, 5, 1⟩⟩,
  ⟨5, ⟨1, 5, 1⟩, ⟨2, 4, 3⟩⟩,
  ⟨10, ⟨5, 2, 2⟩, ⟨5, 3, 0⟩⟩,
  ⟨18, ⟨5, 3, 0⟩, ⟨3, 5, 1⟩⟩,
  ⟨41, ⟨3, 5, 1⟩, ⟨5, 3, 2⟩⟩]

private theorem level_14 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 42) :
    covered 14 d := by
  exact ofVerified 14 41 rows_14 3 (by decide) d hlo (by omega) hlo

private def rows_15 : List Interval := [
  ⟨3, ⟨4, 3, 2⟩, ⟨0, 5, 1⟩⟩,
  ⟨5, ⟨5, 2, 2⟩, ⟨5, 3, 0⟩⟩,
  ⟨7, ⟨5, 3, 1⟩, ⟨5, 1, 3⟩⟩,
  ⟨9, ⟨5, 3, 1⟩, ⟨3, 5, 1⟩⟩,
  ⟨16, ⟨3, 5, 1⟩, ⟨5, 2, 3⟩⟩,
  ⟨44, ⟨5, 3, 2⟩, ⟨6, 1, 1⟩⟩]

private theorem level_15 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 45) :
    covered 15 d := by
  exact ofVerified 15 44 rows_15 3 (by decide) d hlo (by omega) hlo

private def rows_16 : List Interval := [
  ⟨3, ⟨5, 2, 2⟩, ⟨5, 3, 0⟩⟩,
  ⟨5, ⟨5, 3, 1⟩, ⟨6, 0, 0⟩⟩,
  ⟨8, ⟨6, 0, 0⟩, ⟨5, 2, 3⟩⟩,
  ⟨10, ⟨6, 1, 1⟩, ⟨3, 5, 2⟩⟩,
  ⟨20, ⟨3, 5, 2⟩, ⟨0, 6, 0⟩⟩,
  ⟨47, ⟨0, 6, 0⟩, ⟨6, 2, 0⟩⟩]

private theorem level_16 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 48) :
    covered 16 d := by
  exact ofVerified 16 47 rows_16 3 (by decide) d hlo (by omega) hlo

private def rows_17 : List Interval := [
  ⟨3, ⟨6, 0, 0⟩, ⟨6, 1, 1⟩⟩,
  ⟨4, ⟨6, 1, 1⟩, ⟨5, 3, 2⟩⟩,
  ⟨5, ⟨6, 1, 1⟩, ⟨5, 2, 3⟩⟩,
  ⟨7, ⟨5, 2, 3⟩, ⟨6, 2, 0⟩⟩,
  ⟨10, ⟨3, 5, 2⟩, ⟨6, 1, 2⟩⟩,
  ⟨20, ⟨6, 1, 2⟩, ⟨5, 0, 4⟩⟩,
  ⟨50, ⟨5, 4, 1⟩, ⟨6, 2, 2⟩⟩]

private theorem level_17 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 51) :
    covered 17 d := by
  exact ofVerified 17 50 rows_17 3 (by decide) d hlo (by omega) hlo

private def rows_18 : List Interval := [
  ⟨3, ⟨6, 1, 1⟩, ⟨4, 3, 3⟩⟩,
  ⟨4, ⟨5, 3, 2⟩, ⟨6, 2, 0⟩⟩,
  ⟨5, ⟨6, 2, 0⟩, ⟨6, 1, 2⟩⟩,
  ⟨7, ⟨6, 1, 2⟩, ⟨5, 4, 1⟩⟩,
  ⟨12, ⟨5, 4, 1⟩, ⟨6, 2, 2⟩⟩,
  ⟨53, ⟨6, 2, 2⟩, ⟨6, 3, 0⟩⟩]

private theorem level_18 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 54) :
    covered 18 d := by
  exact ofVerified 18 53 rows_18 3 (by decide) d hlo (by omega) hlo

private def rows_19 : List Interval := [
  ⟨3, ⟨6, 2, 0⟩, ⟨6, 1, 2⟩⟩,
  ⟨4, ⟨6, 1, 2⟩, ⟨3, 5, 2⟩⟩,
  ⟨6, ⟨5, 4, 0⟩, ⟨6, 2, 2⟩⟩,
  ⟨11, ⟨6, 2, 2⟩, ⟨6, 3, 0⟩⟩,
  ⟨16, ⟨6, 3, 0⟩, ⟨2, 5, 4⟩⟩,
  ⟨30, ⟨6, 1, 3⟩, ⟨1, 6, 3⟩⟩,
  ⟨56, ⟨3, 6, 1⟩, ⟨6, 3, 2⟩⟩]

private theorem level_19 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 57) :
    covered 19 d := by
  exact ofVerified 19 56 rows_19 3 (by decide) d hlo (by omega) hlo

private def rows_20 : List Interval := [
  ⟨3, ⟨6, 1, 2⟩, ⟨3, 3, 4⟩⟩,
  ⟨4, ⟨5, 4, 1⟩, ⟨6, 2, 2⟩⟩,
  ⟨6, ⟨4, 5, 1⟩, ⟨6, 3, 1⟩⟩,
  ⟨7, ⟨6, 3, 1⟩, ⟨6, 1, 3⟩⟩,
  ⟨9, ⟨6, 1, 3⟩, ⟨2, 0, 6⟩⟩,
  ⟨12, ⟨6, 1, 3⟩, ⟨3, 6, 1⟩⟩,
  ⟨23, ⟨3, 6, 1⟩, ⟨5, 4, 3⟩⟩,
  ⟨59, ⟨5, 4, 3⟩, ⟨5, 5, 1⟩⟩]

private theorem level_20 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 60) :
    covered 20 d := by
  exact ofVerified 20 59 rows_20 3 (by decide) d hlo (by omega) hlo

private def rows_21 : List Interval := [
  ⟨3, ⟨5, 4, 0⟩, ⟨6, 2, 2⟩⟩,
  ⟨4, ⟨6, 3, 0⟩, ⟨6, 3, 1⟩⟩,
  ⟨5, ⟨6, 3, 1⟩, ⟨6, 1, 3⟩⟩,
  ⟨7, ⟨5, 2, 4⟩, ⟨6, 3, 2⟩⟩,
  ⟨10, ⟨6, 3, 2⟩, ⟨1, 6, 3⟩⟩,
  ⟨13, ⟨6, 2, 3⟩, ⟨5, 3, 4⟩⟩,
  ⟨20, ⟨5, 4, 3⟩, ⟨5, 5, 1⟩⟩,
  ⟨62, ⟨5, 5, 1⟩, ⟨7, 1, 1⟩⟩]

private theorem level_21 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 63) :
    covered 21 d := by
  exact ofVerified 21 62 rows_21 3 (by decide) d hlo (by omega) hlo

private def rows_22 : List Interval := [
  ⟨3, ⟨6, 3, 0⟩, ⟨6, 3, 1⟩⟩,
  ⟨4, ⟨6, 1, 3⟩, ⟨7, 0, 0⟩⟩,
  ⟨5, ⟨5, 2, 4⟩, ⟨7, 0, 1⟩⟩,
  ⟨8, ⟨6, 2, 3⟩, ⟨7, 1, 1⟩⟩,
  ⟨16, ⟨7, 1, 1⟩, ⟨6, 4, 1⟩⟩,
  ⟨65, ⟨6, 4, 1⟩, ⟨7, 2, 0⟩⟩]

private theorem level_22 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 66) :
    covered 22 d := by
  exact ofVerified 22 65 rows_22 3 (by decide) d hlo (by omega) hlo

private def rows_23 : List Interval := [
  ⟨3, ⟨6, 0, 3⟩, ⟨7, 0, 1⟩⟩,
  ⟨4, ⟨7, 0, 1⟩, ⟨7, 1, 1⟩⟩,
  ⟨5, ⟨7, 1, 1⟩, ⟨4, 2, 5⟩⟩,
  ⟨7, ⟨5, 4, 3⟩, ⟨6, 4, 0⟩⟩,
  ⟨11, ⟨6, 4, 0⟩, ⟨7, 1, 2⟩⟩,
  ⟨19, ⟨7, 2, 0⟩, ⟨6, 4, 2⟩⟩,
  ⟨68, ⟨6, 4, 2⟩, ⟨7, 2, 2⟩⟩]

private theorem level_23 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 69) :
    covered 23 d := by
  exact ofVerified 23 68 rows_23 3 (by decide) d hlo (by omega) hlo

private def rows_24 : List Interval := [
  ⟨3, ⟨7, 1, 1⟩, ⟨6, 3, 2⟩⟩,
  ⟨4, ⟨6, 2, 3⟩, ⟨3, 6, 1⟩⟩,
  ⟨5, ⟨7, 2, 0⟩, ⟨7, 1, 2⟩⟩,
  ⟨7, ⟨7, 1, 2⟩, ⟨6, 1, 4⟩⟩,
  ⟨9, ⟨6, 3, 3⟩, ⟨6, 4, 2⟩⟩,
  ⟨14, ⟨6, 4, 2⟩, ⟨4, 6, 2⟩⟩,
  ⟨71, ⟨7, 2, 2⟩, ⟨7, 3, 0⟩⟩]

private theorem level_24 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 72) :
    covered 24 d := by
  exact ofVerified 24 71 rows_24 3 (by decide) d hlo (by omega) hlo

private def rows_25 : List Interval := [
  ⟨3, ⟨6, 2, 3⟩, ⟨7, 2, 0⟩⟩,
  ⟨4, ⟨7, 2, 0⟩, ⟨6, 4, 1⟩⟩,
  ⟨5, ⟨7, 1, 2⟩, ⟨6, 3, 3⟩⟩,
  ⟨7, ⟨5, 5, 2⟩, ⟨0, 7, 1⟩⟩,
  ⟨12, ⟨7, 2, 2⟩, ⟨7, 3, 0⟩⟩,
  ⟨24, ⟨7, 3, 0⟩, ⟨6, 4, 3⟩⟩,
  ⟨74, ⟨6, 4, 3⟩, ⟨7, 3, 2⟩⟩]

private theorem level_25 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 75) :
    covered 25 d := by
  exact ofVerified 25 74 rows_25 3 (by decide) d hlo (by omega) hlo

private def rows_26 : List Interval := [
  ⟨3, ⟨7, 1, 2⟩, ⟨6, 4, 1⟩⟩,
  ⟨4, ⟨5, 3, 4⟩, ⟨7, 2, 2⟩⟩,
  ⟨6, ⟨7, 2, 2⟩, ⟨7, 3, 0⟩⟩,
  ⟨8, ⟨7, 3, 1⟩, ⟨7, 1, 3⟩⟩,
  ⟨12, ⟨7, 1, 3⟩, ⟨6, 4, 3⟩⟩,
  ⟨21, ⟨6, 4, 3⟩, ⟨6, 5, 1⟩⟩,
  ⟨41, ⟨6, 5, 1⟩, ⟨5, 1, 6⟩⟩,
  ⟨77, ⟨6, 1, 5⟩, ⟨6, 5, 2⟩⟩]

private theorem level_26 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 78) :
    covered 26 d := by
  exact ofVerified 26 77 rows_26 3 (by decide) d hlo (by omega) hlo

private def rows_27 : List Interval := [
  ⟨3, ⟨6, 4, 1⟩, ⟨3, 3, 5⟩⟩,
  ⟨4, ⟨7, 2, 2⟩, ⟨7, 3, 0⟩⟩,
  ⟨5, ⟨7, 3, 1⟩, ⟨7, 1, 3⟩⟩,
  ⟨7, ⟨2, 7, 0⟩, ⟨5, 5, 3⟩⟩,
  ⟨9, ⟨5, 5, 3⟩, ⟨7, 2, 3⟩⟩,
  ⟨13, ⟨7, 2, 3⟩, ⟨5, 6, 1⟩⟩,
  ⟨24, ⟨5, 6, 1⟩, ⟨6, 5, 2⟩⟩,
  ⟨80, ⟨6, 5, 2⟩, ⟨7, 4, 1⟩⟩]

private theorem level_27 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 81) :
    covered 27 d := by
  exact ofVerified 27 80 rows_27 3 (by decide) d hlo (by omega) hlo

private def rows_28 : List Interval := [
  ⟨3, ⟨7, 2, 2⟩, ⟨7, 3, 0⟩⟩,
  ⟨4, ⟨7, 3, 1⟩, ⟨7, 1, 3⟩⟩,
  ⟨5, ⟨7, 1, 3⟩, ⟨2, 7, 1⟩⟩,
  ⟨7, ⟨7, 3, 2⟩, ⟨6, 5, 1⟩⟩,
  ⟨10, ⟨3, 7, 1⟩, ⟨6, 0, 5⟩⟩,
  ⟨14, ⟨6, 1, 5⟩, ⟨7, 4, 0⟩⟩,
  ⟨23, ⟨6, 5, 2⟩, ⟨7, 1, 4⟩⟩,
  ⟨83, ⟨7, 4, 1⟩, ⟨8, 1, 1⟩⟩]

private theorem level_28 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 84) :
    covered 28 d := by
  exact ofVerified 28 83 rows_28 3 (by decide) d hlo (by omega) hlo

private def rows_29 : List Interval := [
  ⟨3, ⟨7, 3, 1⟩, ⟨7, 0, 3⟩⟩,
  ⟨4, ⟨3, 4, 5⟩, ⟨7, 3, 2⟩⟩,
  ⟨5, ⟨7, 3, 2⟩, ⟨6, 5, 0⟩⟩,
  ⟨6, ⟨6, 5, 1⟩, ⟨8, 0, 1⟩⟩,
  ⟨8, ⟨5, 6, 1⟩, ⟨8, 1, 1⟩⟩,
  ⟨11, ⟨8, 0, 1⟩, ⟨7, 1, 4⟩⟩,
  ⟨20, ⟨8, 1, 1⟩, ⟨7, 4, 2⟩⟩,
  ⟨86, ⟨7, 4, 2⟩, ⟨8, 2, 0⟩⟩]

private theorem level_29 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 87) :
    covered 29 d := by
  exact ofVerified 29 86 rows_29 3 (by decide) d hlo (by omega) hlo

private def rows_30 : List Interval := [
  ⟨3, ⟨7, 1, 3⟩, ⟨6, 2, 4⟩⟩,
  ⟨4, ⟨8, 0, 0⟩, ⟨8, 1, 1⟩⟩,
  ⟨5, ⟨8, 1, 1⟩, ⟨7, 4, 1⟩⟩,
  ⟨7, ⟨7, 4, 1⟩, ⟨7, 3, 3⟩⟩,
  ⟨11, ⟨7, 1, 4⟩, ⟨8, 0, 2⟩⟩,
  ⟨17, ⟨8, 0, 2⟩, ⟨5, 6, 3⟩⟩,
  ⟨24, ⟨5, 6, 3⟩, ⟨3, 6, 5⟩⟩,
  ⟨40, ⟨5, 3, 6⟩, ⟨1, 8, 2⟩⟩,
  ⟨89, ⟨2, 8, 1⟩, ⟨8, 2, 2⟩⟩]

private theorem level_30 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 90) :
    covered 30 d := by
  exact ofVerified 30 89 rows_30 3 (by decide) d hlo (by omega) hlo

private def rows_31 : List Interval := [
  ⟨3, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩⟩,
  ⟨4, ⟨8, 1, 1⟩, ⟨7, 4, 0⟩⟩,
  ⟨5, ⟨7, 4, 1⟩, ⟨8, 2, 0⟩⟩,
  ⟨6, ⟨8, 2, 0⟩, ⟨8, 1, 2⟩⟩,
  ⟨8, ⟨8, 1, 2⟩, ⟨7, 2, 4⟩⟩,
  ⟨10, ⟨7, 2, 4⟩, ⟨8, 2, 2⟩⟩,
  ⟨14, ⟨6, 5, 3⟩, ⟨8, 2, 2⟩⟩,
  ⟨92, ⟨8, 2, 2⟩, ⟨8, 3, 0⟩⟩]

private theorem level_31 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 93) :
    covered 31 d := by
  exact ofVerified 31 92 rows_31 3 (by decide) d hlo (by omega) hlo

private def rows_32 : List Interval := [
  ⟨3, ⟨6, 5, 0⟩, ⟨8, 2, 0⟩⟩,
  ⟨4, ⟨8, 2, 0⟩, ⟨8, 1, 2⟩⟩,
  ⟨5, ⟨8, 1, 2⟩, ⟨7, 4, 2⟩⟩,
  ⟨6, ⟨7, 4, 2⟩, ⟨7, 2, 4⟩⟩,
  ⟨7, ⟨7, 2, 4⟩, ⟨8, 2, 2⟩⟩,
  ⟨13, ⟨8, 2, 2⟩, ⟨8, 3, 0⟩⟩,
  ⟨22, ⟨8, 3, 0⟩, ⟨7, 5, 1⟩⟩,
  ⟨95, ⟨7, 5, 1⟩, ⟨8, 3, 2⟩⟩]

private theorem level_32 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 96) :
    covered 32 d := by
  exact ofVerified 32 95 rows_32 3 (by decide) d hlo (by omega) hlo

private def rows_33 : List Interval := [
  ⟨3, ⟨8, 2, 0⟩, ⟨8, 1, 2⟩⟩,
  ⟨4, ⟨7, 3, 3⟩, ⟨7, 4, 2⟩⟩,
  ⟨6, ⟨8, 2, 2⟩, ⟨8, 3, 0⟩⟩,
  ⟨8, ⟨8, 3, 0⟩, ⟨8, 1, 3⟩⟩,
  ⟨11, ⟨8, 3, 1⟩, ⟨7, 5, 1⟩⟩,
  ⟨19, ⟨7, 5, 1⟩, ⟨8, 2, 3⟩⟩,
  ⟨36, ⟨8, 3, 2⟩, ⟨5, 7, 2⟩⟩,
  ⟨98, ⟨7, 2, 5⟩, ⟨7, 4, 4⟩⟩]

private theorem level_33 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 99) :
    covered 33 d := by
  exact ofVerified 33 98 rows_33 3 (by decide) d hlo (by omega) hlo

private def rows_34 : List Interval := [
  ⟨3, ⟨5, 6, 1⟩, ⟨7, 3, 3⟩⟩,
  ⟨4, ⟨8, 2, 2⟩, ⟨8, 3, 0⟩⟩,
  ⟨5, ⟨8, 3, 1⟩, ⟨8, 1, 3⟩⟩,
  ⟨7, ⟨8, 1, 3⟩, ⟨7, 5, 1⟩⟩,
  ⟨9, ⟨7, 5, 1⟩, ⟨8, 2, 3⟩⟩,
  ⟨12, ⟨8, 3, 2⟩, ⟨7, 5, 2⟩⟩,
  ⟨18, ⟨7, 5, 2⟩, ⟨5, 7, 2⟩⟩,
  ⟨35, ⟨5, 7, 2⟩, ⟨6, 6, 3⟩⟩,
  ⟨101, ⟨7, 4, 4⟩, ⟨8, 4, 1⟩⟩]

private theorem level_34 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 102) :
    covered 34 d := by
  exact ofVerified 34 101 rows_34 3 (by decide) d hlo (by omega) hlo

private def rows_35 : List Interval := [
  ⟨3, ⟨8, 2, 2⟩, ⟨8, 3, 0⟩⟩,
  ⟨4, ⟨8, 3, 1⟩, ⟨8, 1, 3⟩⟩,
  ⟨5, ⟨8, 1, 3⟩, ⟨7, 5, 0⟩⟩,
  ⟨6, ⟨8, 3, 2⟩, ⟨8, 2, 3⟩⟩,
  ⟨8, ⟨8, 2, 3⟩, ⟨7, 5, 2⟩⟩,
  ⟨10, ⟨7, 5, 2⟩, ⟨6, 4, 5⟩⟩,
  ⟨12, ⟨6, 4, 5⟩, ⟨5, 7, 2⟩⟩,
  ⟨17, ⟨5, 7, 2⟩, ⟨8, 4, 1⟩⟩,
  ⟨30, ⟨8, 4, 0⟩, ⟨7, 5, 3⟩⟩,
  ⟨104, ⟨8, 3, 3⟩, ⟨8, 4, 2⟩⟩]

private theorem level_35 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 105) :
    covered 35 d := by
  exact ofVerified 35 104 rows_35 3 (by decide) d hlo (by omega) hlo

private def rows_36 : List Interval := [
  ⟨3, ⟨8, 3, 1⟩, ⟨8, 0, 3⟩⟩,
  ⟨4, ⟨8, 1, 3⟩, ⟨3, 4, 6⟩⟩,
  ⟨5, ⟨8, 3, 2⟩, ⟨2, 3, 7⟩⟩,
  ⟨6, ⟨8, 2, 3⟩, ⟨6, 6, 2⟩⟩,
  ⟨8, ⟨2, 8, 2⟩, ⟨6, 4, 5⟩⟩,
  ⟨12, ⟨8, 4, 0⟩, ⟨8, 1, 4⟩⟩,
  ⟨21, ⟨8, 3, 3⟩, ⟨8, 4, 2⟩⟩,
  ⟨107, ⟨8, 4, 2⟩, ⟨9, 1, 1⟩⟩]

private theorem level_36 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 108) :
    covered 36 d := by
  exact ofVerified 36 107 rows_36 3 (by decide) d hlo (by omega) hlo

private def rows_37 : List Interval := [
  ⟨3, ⟨8, 1, 3⟩, ⟨6, 2, 5⟩⟩,
  ⟨4, ⟨8, 3, 2⟩, ⟨7, 3, 4⟩⟩,
  ⟨5, ⟨4, 4, 6⟩, ⟨9, 0, 0⟩⟩,
  ⟨8, ⟨8, 4, 0⟩, ⟨9, 0, 0⟩⟩,
  ⟨10, ⟨9, 0, 0⟩, ⟨9, 1, 1⟩⟩,
  ⟨13, ⟨9, 1, 1⟩, ⟨8, 2, 4⟩⟩,
  ⟨17, ⟨9, 1, 1⟩, ⟨0, 8, 4⟩⟩,
  ⟨27, ⟨9, 1, 1⟩, ⟨7, 6, 0⟩⟩,
  ⟨110, ⟨7, 6, 0⟩, ⟨9, 2, 0⟩⟩]

private theorem level_37 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 111) :
    covered 37 d := by
  exact ofVerified 37 110 rows_37 3 (by decide) d hlo (by omega) hlo

private def rows_38 : List Interval := [
  ⟨3, ⟨8, 3, 2⟩, ⟨8, 2, 3⟩⟩,
  ⟨4, ⟨2, 6, 5⟩, ⟨9, 1, 1⟩⟩,
  ⟨5, ⟨9, 0, 1⟩, ⟨9, 1, 1⟩⟩,
  ⟨7, ⟨9, 1, 1⟩, ⟨8, 4, 2⟩⟩,
  ⟨9, ⟨8, 4, 2⟩, ⟨9, 2, 0⟩⟩,
  ⟨12, ⟨8, 2, 4⟩, ⟨9, 1, 2⟩⟩,
  ⟨17, ⟨9, 2, 0⟩, ⟨6, 7, 1⟩⟩,
  ⟨31, ⟨6, 7, 1⟩, ⟨7, 6, 2⟩⟩,
  ⟨113, ⟨8, 4, 3⟩, ⟨9, 2, 2⟩⟩]

private theorem level_38 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 114) :
    covered 38 d := by
  exact ofVerified 38 113 rows_38 3 (by decide) d hlo (by omega) hlo

private def rows_39 : List Interval := [
  ⟨3, ⟨9, 0, 0⟩, ⟨9, 1, 1⟩⟩,
  ⟨4, ⟨9, 1, 1⟩, ⟨5, 7, 1⟩⟩,
  ⟨5, ⟨8, 3, 3⟩, ⟨9, 2, 0⟩⟩,
  ⟨6, ⟨9, 2, 0⟩, ⟨9, 1, 2⟩⟩,
  ⟨8, ⟨9, 1, 2⟩, ⟨4, 8, 1⟩⟩,
  ⟨9, ⟨9, 2, 0⟩, ⟨7, 6, 1⟩⟩,
  ⟨13, ⟨7, 6, 1⟩, ⟨8, 4, 3⟩⟩,
  ⟨23, ⟨8, 4, 3⟩, ⟨8, 5, 1⟩⟩,
  ⟨116, ⟨9, 2, 2⟩, ⟨9, 3, 0⟩⟩]

private theorem level_39 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 117) :
    covered 39 d := by
  exact ofVerified 39 116 rows_39 3 (by decide) d hlo (by omega) hlo

private def rows_40 : List Interval := [
  ⟨3, ⟨9, 1, 1⟩, ⟨8, 4, 1⟩⟩,
  ⟨4, ⟨9, 2, 0⟩, ⟨9, 1, 2⟩⟩,
  ⟨5, ⟨9, 2, 0⟩, ⟨7, 5, 3⟩⟩,
  ⟨6, ⟨9, 1, 2⟩, ⟨4, 5, 6⟩⟩,
  ⟨8, ⟨7, 6, 0⟩, ⟨8, 4, 3⟩⟩,
  ⟨14, ⟨9, 2, 2⟩, ⟨9, 3, 0⟩⟩,
  ⟨26, ⟨9, 3, 0⟩, ⟨8, 5, 2⟩⟩,
  ⟨119, ⟨8, 5, 2⟩, ⟨9, 3, 2⟩⟩]

private theorem level_40 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 120) :
    covered 40 d := by
  exact ofVerified 40 119 rows_40 3 (by decide) d hlo (by omega) hlo

private def rows_41 : List Interval := [
  ⟨3, ⟨9, 2, 0⟩, ⟨9, 1, 2⟩⟩,
  ⟨4, ⟨9, 1, 2⟩, ⟨7, 4, 4⟩⟩,
  ⟨5, ⟨8, 2, 4⟩, ⟨9, 2, 2⟩⟩,
  ⟨7, ⟨9, 2, 2⟩, ⟨9, 3, 0⟩⟩,
  ⟨9, ⟨9, 3, 1⟩, ⟨9, 1, 3⟩⟩,
  ⟨13, ⟨9, 1, 3⟩, ⟨8, 5, 2⟩⟩,
  ⟨20, ⟨8, 5, 2⟩, ⟨9, 2, 3⟩⟩,
  ⟨33, ⟨9, 3, 2⟩, ⟨8, 4, 4⟩⟩,
  ⟨122, ⟨8, 4, 4⟩, ⟨8, 5, 3⟩⟩]

private theorem level_41 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 123) :
    covered 41 d := by
  exact ofVerified 41 122 rows_41 3 (by decide) d hlo (by omega) hlo

private def rows_42 : List Interval := [
  ⟨3, ⟨9, 1, 2⟩, ⟨8, 4, 2⟩⟩,
  ⟨4, ⟨9, 2, 2⟩, ⟨9, 3, 0⟩⟩,
  ⟨6, ⟨9, 3, 0⟩, ⟨9, 1, 3⟩⟩,
  ⟨7, ⟨9, 3, 1⟩, ⟨6, 6, 4⟩⟩,
  ⟨9, ⟨6, 7, 2⟩, ⟨9, 3, 2⟩⟩,
  ⟨12, ⟨9, 3, 2⟩, ⟨7, 6, 3⟩⟩,
  ⟨16, ⟨8, 2, 5⟩, ⟨8, 4, 4⟩⟩,
  ⟨31, ⟨8, 4, 4⟩, ⟨8, 5, 3⟩⟩,
  ⟨125, ⟨8, 5, 3⟩, ⟨9, 4, 1⟩⟩]

private theorem level_42 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 126) :
    covered 42 d := by
  exact ofVerified 42 125 rows_42 3 (by decide) d hlo (by omega) hlo

private def rows_43 : List Interval := [
  ⟨3, ⟨1, 8, 2⟩, ⟨9, 2, 2⟩⟩,
  ⟨4, ⟨9, 3, 1⟩, ⟨9, 1, 3⟩⟩,
  ⟨5, ⟨9, 1, 3⟩, ⟨7, 6, 2⟩⟩,
  ⟨6, ⟨7, 6, 2⟩, ⟨9, 3, 2⟩⟩,
  ⟨8, ⟨9, 2, 3⟩, ⟨5, 8, 0⟩⟩,
  ⟨11, ⟨8, 2, 5⟩, ⟨8, 4, 4⟩⟩,
  ⟨15, ⟨8, 4, 4⟩, ⟨8, 5, 3⟩⟩,
  ⟨25, ⟨8, 5, 3⟩, ⟨9, 1, 4⟩⟩,
  ⟨128, ⟨9, 3, 3⟩, ⟨9, 4, 2⟩⟩]

private theorem level_43 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 129) :
    covered 43 d := by
  exact ofVerified 43 128 rows_43 3 (by decide) d hlo (by omega) hlo

private def rows_44 : List Interval := [
  ⟨3, ⟨9, 3, 0⟩, ⟨9, 3, 1⟩⟩,
  ⟨4, ⟨9, 1, 3⟩, ⟨8, 3, 4⟩⟩,
  ⟨5, ⟨9, 3, 2⟩, ⟨9, 2, 3⟩⟩,
  ⟨6, ⟨9, 2, 3⟩, ⟨5, 5, 6⟩⟩,
  ⟨7, ⟨7, 2, 6⟩, ⟨8, 2, 5⟩⟩,
  ⟨8, ⟨8, 2, 5⟩, ⟨9, 4, 0⟩⟩,
  ⟨10, ⟨8, 4, 4⟩, ⟨8, 5, 3⟩⟩,
  ⟨12, ⟨9, 4, 1⟩, ⟨9, 1, 4⟩⟩,
  ⟨22, ⟨9, 3, 3⟩, ⟨9, 4, 2⟩⟩,
  ⟨44, ⟨9, 4, 2⟩, ⟨8, 1, 6⟩⟩,
  ⟨131, ⟨8, 1, 6⟩, ⟨8, 6, 2⟩⟩]

private theorem level_44 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 132) :
    covered 44 d := by
  exact ofVerified 44 131 rows_44 3 (by decide) d hlo (by omega) hlo

private def rows_45 : List Interval := [
  ⟨3, ⟨9, 0, 3⟩, ⟨9, 1, 3⟩⟩,
  ⟨4, ⟨9, 3, 2⟩, ⟨9, 2, 3⟩⟩,
  ⟨5, ⟨8, 5, 2⟩, ⟨5, 6, 5⟩⟩,
  ⟨6, ⟨8, 2, 5⟩, ⟨9, 4, 1⟩⟩,
  ⟨8, ⟨9, 4, 1⟩, ⟨9, 1, 4⟩⟩,
  ⟨11, ⟨9, 3, 3⟩, ⟨9, 4, 2⟩⟩,
  ⟨14, ⟨9, 4, 2⟩, ⟨8, 6, 1⟩⟩,
  ⟨21, ⟨8, 6, 1⟩, ⟨8, 0, 6⟩⟩,
  ⟨42, ⟨8, 0, 6⟩, ⟨8, 4, 5⟩⟩,
  ⟨134, ⟨8, 6, 2⟩, ⟨10, 1, 1⟩⟩]

private theorem level_45 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 135) :
    covered 45 d := by
  exact ofVerified 45 134 rows_45 3 (by decide) d hlo (by omega) hlo

private def rows_46 : List Interval := [
  ⟨3, ⟨8, 5, 1⟩, ⟨9, 3, 2⟩⟩,
  ⟨4, ⟨8, 5, 2⟩, ⟨8, 1, 5⟩⟩,
  ⟨5, ⟨9, 4, 1⟩, ⟨9, 3, 3⟩⟩,
  ⟨7, ⟨9, 3, 3⟩, ⟨9, 4, 2⟩⟩,
  ⟨10, ⟨9, 4, 2⟩, ⟨10, 1, 1⟩⟩,
  ⟨14, ⟨10, 0, 1⟩, ⟨6, 8, 1⟩⟩,
  ⟨21, ⟨8, 1, 6⟩, ⟨8, 4, 5⟩⟩,
  ⟨30, ⟨10, 1, 1⟩, ⟨9, 3, 4⟩⟩,
  ⟨137, ⟨9, 4, 3⟩, ⟨10, 2, 0⟩⟩]

private theorem level_46 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 138) :
    covered 46 d := by
  exact ofVerified 46 137 rows_46 3 (by decide) d hlo (by omega) hlo

private def rows_47 : List Interval := [
  ⟨3, ⟨9, 2, 3⟩, ⟨7, 6, 2⟩⟩,
  ⟨4, ⟨9, 4, 1⟩, ⟨10, 0, 1⟩⟩,
  ⟨5, ⟨10, 0, 0⟩, ⟨10, 1, 1⟩⟩,
  ⟨7, ⟨10, 1, 1⟩, ⟨8, 6, 0⟩⟩,
  ⟨8, ⟨10, 1, 1⟩, ⟨6, 5, 6⟩⟩,
  ⟨10, ⟨7, 6, 4⟩, ⟨10, 2, 0⟩⟩,
  ⟨15, ⟨8, 6, 2⟩, ⟨9, 3, 4⟩⟩,
  ⟨24, ⟨10, 2, 0⟩, ⟨9, 5, 1⟩⟩,
  ⟨140, ⟨9, 5, 1⟩, ⟨10, 2, 2⟩⟩]

private theorem level_47 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 141) :
    covered 47 d := by
  exact ofVerified 47 140 rows_47 3 (by decide) d hlo (by omega) hlo

private def rows_48 : List Interval := [
  ⟨3, ⟨8, 5, 2⟩, ⟨10, 0, 1⟩⟩,
  ⟨4, ⟨10, 1, 1⟩, ⟨9, 4, 2⟩⟩,
  ⟨5, ⟨10, 1, 1⟩, ⟨4, 6, 6⟩⟩,
  ⟨7, ⟨8, 6, 1⟩, ⟨10, 1, 2⟩⟩,
  ⟨9, ⟨10, 2, 0⟩, ⟨9, 4, 3⟩⟩,
  ⟨12, ⟨9, 4, 3⟩, ⟨9, 5, 1⟩⟩,
  ⟨17, ⟨9, 5, 1⟩, ⟨9, 1, 5⟩⟩,
  ⟨143, ⟨10, 2, 2⟩, ⟨10, 3, 0⟩⟩]

private theorem level_48 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 144) :
    covered 48 d := by
  exact ofVerified 48 143 rows_48 3 (by decide) d hlo (by omega) hlo

private def rows_49 : List Interval := [
  ⟨3, ⟨10, 1, 1⟩, ⟨8, 1, 5⟩⟩,
  ⟨4, ⟨9, 4, 2⟩, ⟨10, 2, 0⟩⟩,
  ⟨5, ⟨10, 2, 0⟩, ⟨7, 7, 1⟩⟩,
  ⟨6, ⟨10, 1, 2⟩, ⟨7, 6, 4⟩⟩,
  ⟨8, ⟨9, 4, 3⟩, ⟨10, 2, 2⟩⟩,
  ⟨15, ⟨10, 2, 2⟩, ⟨10, 3, 0⟩⟩,
  ⟨19, ⟨10, 3, 0⟩, ⟨10, 1, 3⟩⟩,
  ⟨34, ⟨10, 3, 1⟩, ⟨9, 4, 4⟩⟩,
  ⟨146, ⟨9, 4, 4⟩, ⟨10, 3, 2⟩⟩]

private theorem level_49 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 147) :
    covered 49 d := by
  exact ofVerified 49 146 rows_49 3 (by decide) d hlo (by omega) hlo

private def rows_50 : List Interval := [
  ⟨3, ⟨9, 3, 3⟩, ⟨10, 2, 0⟩⟩,
  ⟨4, ⟨10, 1, 2⟩, ⟨8, 6, 1⟩⟩,
  ⟨5, ⟨5, 4, 7⟩, ⟨10, 2, 2⟩⟩,
  ⟨7, ⟨10, 2, 2⟩, ⟨10, 3, 0⟩⟩,
  ⟨9, ⟨10, 3, 0⟩, ⟨10, 1, 3⟩⟩,
  ⟨12, ⟨10, 1, 3⟩, ⟨9, 2, 5⟩⟩,
  ⟨17, ⟨9, 2, 5⟩, ⟨9, 4, 4⟩⟩,
  ⟨32, ⟨9, 4, 4⟩, ⟨9, 5, 3⟩⟩,
  ⟨61, ⟨9, 5, 3⟩, ⟨3, 10, 2⟩⟩,
  ⟨149, ⟨8, 6, 4⟩, ⟨8, 7, 2⟩⟩]

private theorem level_50 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 150) :
    covered 50 d := by
  exact ofVerified 50 149 rows_50 3 (by decide) d hlo (by omega) hlo

private def rows_51 : List Interval := [
  ⟨3, ⟨10, 1, 2⟩, ⟨8, 5, 3⟩⟩,
  ⟨4, ⟨8, 6, 1⟩, ⟨10, 2, 2⟩⟩,
  ⟨5, ⟨10, 2, 2⟩, ⟨10, 3, 0⟩⟩,
  ⟨6, ⟨10, 3, 1⟩, ⟨10, 1, 3⟩⟩,
  ⟨7, ⟨10, 3, 1⟩, ⟨7, 7, 3⟩⟩,
  ⟨9, ⟨8, 6, 3⟩, ⟨9, 2, 5⟩⟩,
  ⟨11, ⟨10, 3, 2⟩, ⟨9, 4, 4⟩⟩,
  ⟨16, ⟨10, 2, 3⟩, ⟨9, 5, 3⟩⟩,
  ⟨22, ⟨9, 5, 3⟩, ⟨8, 6, 4⟩⟩,
  ⟨39, ⟨8, 6, 4⟩, ⟨8, 7, 2⟩⟩,
  ⟨152, ⟨8, 7, 2⟩, ⟨10, 4, 1⟩⟩]

private theorem level_51 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 153) :
    covered 51 d := by
  exact ofVerified 51 152 rows_51 3 (by decide) d hlo (by omega) hlo

private def rows_52 : List Interval := [
  ⟨3, ⟨8, 5, 3⟩, ⟨9, 2, 4⟩⟩,
  ⟨4, ⟨10, 3, 0⟩, ⟨10, 3, 1⟩⟩,
  ⟨5, ⟨10, 3, 1⟩, ⟨0, 0, 9⟩⟩,
  ⟨6, ⟨10, 1, 3⟩, ⟨0, 9, 4⟩⟩,
  ⟨7, ⟨10, 3, 2⟩, ⟨10, 2, 3⟩⟩,
  ⟨8, ⟨10, 3, 2⟩, ⟨9, 4, 4⟩⟩,
  ⟨10, ⟨9, 4, 4⟩, ⟨9, 5, 3⟩⟩,
  ⟨14, ⟨9, 5, 3⟩, ⟨7, 8, 0⟩⟩,
  ⟨20, ⟨8, 6, 4⟩, ⟨10, 4, 1⟩⟩,
  ⟨30, ⟨10, 4, 1⟩, ⟨9, 6, 1⟩⟩,
  ⟨155, ⟨10, 3, 3⟩, ⟨10, 4, 2⟩⟩]

private theorem level_52 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 156) :
    covered 52 d := by
  exact ofVerified 52 155 rows_52 3 (by decide) d hlo (by omega) hlo

private def rows_53 : List Interval := [
  ⟨3, ⟨10, 2, 2⟩, ⟨10, 3, 0⟩⟩,
  ⟨4, ⟨10, 1, 3⟩, ⟨8, 5, 4⟩⟩,
  ⟨5, ⟨10, 3, 2⟩, ⟨10, 2, 3⟩⟩,
  ⟨6, ⟨10, 3, 2⟩, ⟨9, 2, 5⟩⟩,
  ⟨8, ⟨9, 4, 4⟩, ⟨9, 5, 3⟩⟩,
  ⟨10, ⟨9, 5, 3⟩, ⟨10, 4, 1⟩⟩,
  ⟨15, ⟨10, 4, 1⟩, ⟨9, 6, 1⟩⟩,
  ⟨28, ⟨9, 6, 1⟩, ⟨10, 2, 4⟩⟩,
  ⟨54, ⟨10, 2, 4⟩, ⟨6, 9, 2⟩⟩,
  ⟨158, ⟨6, 9, 2⟩, ⟨8, 6, 5⟩⟩]

private theorem level_53 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 159) :
    covered 53 d := by
  exact ofVerified 53 158 rows_53 3 (by decide) d hlo (by omega) hlo

private def rows_54 : List Interval := [
  ⟨3, ⟨10, 3, 1⟩, ⟨10, 0, 3⟩⟩,
  ⟨4, ⟨10, 3, 2⟩, ⟨10, 2, 3⟩⟩,
  ⟨5, ⟨10, 2, 3⟩, ⟨0, 9, 4⟩⟩,
  ⟨6, ⟨9, 4, 4⟩, ⟨10, 4, 1⟩⟩,
  ⟨8, ⟨10, 4, 1⟩, ⟨10, 3, 3⟩⟩,
  ⟨11, ⟨10, 3, 3⟩, ⟨10, 4, 2⟩⟩,
  ⟨16, ⟨10, 4, 2⟩, ⟨9, 6, 2⟩⟩,
  ⟨23, ⟨9, 6, 2⟩, ⟨9, 2, 6⟩⟩,
  ⟨35, ⟨9, 2, 6⟩, ⟨7, 5, 7⟩⟩,
  ⟨66, ⟨7, 5, 7⟩, ⟨6, 8, 5⟩⟩,
  ⟨161, ⟨8, 6, 5⟩, ⟨10, 4, 3⟩⟩]

private theorem level_54 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 162) :
    covered 54 d := by
  exact ofVerified 54 161 rows_54 3 (by decide) d hlo (by omega) hlo

private def rows_55 : List Interval := [
  ⟨3, ⟨10, 1, 3⟩, ⟨9, 3, 4⟩⟩,
  ⟨4, ⟨10, 2, 3⟩, ⟨7, 4, 6⟩⟩,
  ⟨5, ⟨10, 4, 0⟩, ⟨10, 4, 1⟩⟩,
  ⟨6, ⟨10, 4, 1⟩, ⟨10, 3, 3⟩⟩,
  ⟨7, ⟨10, 3, 3⟩, ⟨10, 4, 2⟩⟩,
  ⟨9, ⟨10, 4, 2⟩, ⟨10, 2, 4⟩⟩,
  ⟨11, ⟨10, 2, 4⟩, ⟨9, 6, 2⟩⟩,
  ⟨14, ⟨9, 6, 2⟩, ⟨9, 4, 5⟩⟩,
  ⟨18, ⟨9, 4, 5⟩, ⟨6, 9, 2⟩⟩,
  ⟨26, ⟨6, 9, 2⟩, ⟨8, 6, 5⟩⟩,
  ⟨50, ⟨8, 6, 5⟩, ⟨9, 3, 6⟩⟩,
  ⟨164, ⟨10, 4, 3⟩, ⟨11, 1, 1⟩⟩]

private theorem level_55 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 165) :
    covered 55 d := by
  exact ofVerified 55 164 rows_55 3 (by decide) d hlo (by omega) hlo

private def rows_56 : List Interval := [
  ⟨3, ⟨10, 3, 2⟩, ⟨10, 2, 3⟩⟩,
  ⟨4, ⟨10, 4, 0⟩, ⟨10, 4, 1⟩⟩,
  ⟨5, ⟨10, 3, 3⟩, ⟨10, 4, 2⟩⟩,
  ⟨7, ⟨10, 4, 2⟩, ⟨10, 2, 4⟩⟩,
  ⟨9, ⟨7, 8, 2⟩, ⟨9, 1, 6⟩⟩,
  ⟨12, ⟨9, 5, 4⟩, ⟨11, 1, 1⟩⟩,
  ⟨24, ⟨11, 1, 1⟩, ⟨10, 5, 0⟩⟩,
  ⟨167, ⟨10, 5, 0⟩, ⟨11, 2, 0⟩⟩]

private theorem level_56 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 168) :
    covered 56 d := by
  exact ofVerified 56 167 rows_56 3 (by decide) d hlo (by omega) hlo

private def rows_57 : List Interval := [
  ⟨3, ⟨8, 5, 4⟩, ⟨10, 4, 0⟩⟩,
  ⟨4, ⟨9, 4, 4⟩, ⟨10, 3, 3⟩⟩,
  ⟨5, ⟨10, 4, 2⟩, ⟨11, 1, 1⟩⟩,
  ⟨6, ⟨11, 0, 1⟩, ⟨11, 1, 1⟩⟩,
  ⟨7, ⟨11, 1, 1⟩, ⟨9, 5, 4⟩⟩,
  ⟨9, ⟨9, 5, 4⟩, ⟨10, 4, 3⟩⟩,
  ⟨13, ⟨10, 4, 3⟩, ⟨11, 2, 0⟩⟩,
  ⟨17, ⟨11, 2, 0⟩, ⟨10, 1, 5⟩⟩,
  ⟨28, ⟨11, 2, 0⟩, ⟨10, 5, 2⟩⟩,
  ⟨170, ⟨10, 5, 2⟩, ⟨11, 2, 2⟩⟩]

private theorem level_57 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 171) :
    covered 57 d := by
  exact ofVerified 57 170 rows_57 3 (by decide) d hlo (by omega) hlo

private def rows_58 : List Interval := [
  ⟨3, ⟨10, 4, 1⟩, ⟨11, 0, 0⟩⟩,
  ⟨4, ⟨11, 0, 1⟩, ⟨11, 1, 1⟩⟩,
  ⟨5, ⟨11, 1, 1⟩, ⟨7, 7, 4⟩⟩,
  ⟨6, ⟨9, 6, 2⟩, ⟨11, 2, 0⟩⟩,
  ⟨8, ⟨11, 2, 0⟩, ⟨10, 5, 1⟩⟩,
  ⟨9, ⟨11, 2, 0⟩, ⟨9, 6, 3⟩⟩,
  ⟨11, ⟨11, 1, 2⟩, ⟨10, 0, 5⟩⟩,
  ⟨17, ⟨10, 1, 5⟩, ⟨11, 2, 2⟩⟩,
  ⟨173, ⟨11, 2, 2⟩, ⟨11, 3, 0⟩⟩]

private theorem level_58 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 174) :
    covered 58 d := by
  exact ofVerified 58 173 rows_58 3 (by decide) d hlo (by omega) hlo

private def rows_59 : List Interval := [
  ⟨3, ⟨11, 0, 1⟩, ⟨11, 1, 1⟩⟩,
  ⟨4, ⟨9, 6, 1⟩, ⟨11, 2, 0⟩⟩,
  ⟨5, ⟨11, 2, 0⟩, ⟨11, 1, 2⟩⟩,
  ⟨6, ⟨11, 2, 0⟩, ⟨10, 5, 0⟩⟩,
  ⟨7, ⟨11, 1, 2⟩, ⟨7, 0, 8⟩⟩,
  ⟨9, ⟨9, 6, 3⟩, ⟨10, 5, 2⟩⟩,
  ⟨16, ⟨11, 2, 2⟩, ⟨11, 3, 0⟩⟩,
  ⟨23, ⟨11, 3, 0⟩, ⟨8, 8, 2⟩⟩,
  ⟨40, ⟨11, 3, 1⟩, ⟨9, 7, 2⟩⟩,
  ⟨176, ⟨10, 5, 3⟩, ⟨11, 3, 2⟩⟩]

private theorem level_59 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 177) :
    covered 59 d := by
  exact ofVerified 59 176 rows_59 3 (by decide) d hlo (by omega) hlo

private def rows_60 : List Interval := [
  ⟨3, ⟨10, 4, 2⟩, ⟨11, 2, 0⟩⟩,
  ⟨4, ⟨11, 2, 0⟩, ⟨8, 6, 4⟩⟩,
  ⟨5, ⟨10, 5, 0⟩, ⟨11, 2, 2⟩⟩,
  ⟨8, ⟨11, 2, 2⟩, ⟨11, 3, 0⟩⟩,
  ⟨10, ⟨11, 3, 1⟩, ⟨11, 1, 3⟩⟩,
  ⟨12, ⟨11, 3, 1⟩, ⟨9, 7, 1⟩⟩,
  ⟨16, ⟨10, 4, 4⟩, ⟨10, 5, 3⟩⟩,
  ⟨22, ⟨10, 5, 3⟩, ⟨11, 2, 3⟩⟩,
  ⟨32, ⟨11, 3, 2⟩, ⟨8, 6, 6⟩⟩,
  ⟨60, ⟨8, 6, 6⟩, ⟨8, 7, 5⟩⟩,
  ⟨179, ⟨8, 8, 3⟩, ⟨10, 6, 1⟩⟩]

private theorem level_60 (d : ℕ) (hlo : 3 ≤ d) (hhi : d < 180) :
    covered 60 d := by
  exact ofVerified 60 179 rows_60 3 (by decide) d hlo (by omega) hlo

private theorem finiteLevels (q d : ℕ) (hq : q ≤ 60) (hlo : 3 ≤ d) (hhi : d < 3 * q) :
    covered q d := by
  have hqlo : 2 ≤ q := by omega
  interval_cases q
  · exact level_2 d hlo hhi
  · exact level_3 d hlo hhi
  · exact level_4 d hlo hhi
  · exact level_5 d hlo hhi
  · exact level_6 d hlo hhi
  · exact level_7 d hlo hhi
  · exact level_8 d hlo hhi
  · exact level_9 d hlo hhi
  · exact level_10 d hlo hhi
  · exact level_11 d hlo hhi
  · exact level_12 d hlo hhi
  · exact level_13 d hlo hhi
  · exact level_14 d hlo hhi
  · exact level_15 d hlo hhi
  · exact level_16 d hlo hhi
  · exact level_17 d hlo hhi
  · exact level_18 d hlo hhi
  · exact level_19 d hlo hhi
  · exact level_20 d hlo hhi
  · exact level_21 d hlo hhi
  · exact level_22 d hlo hhi
  · exact level_23 d hlo hhi
  · exact level_24 d hlo hhi
  · exact level_25 d hlo hhi
  · exact level_26 d hlo hhi
  · exact level_27 d hlo hhi
  · exact level_28 d hlo hhi
  · exact level_29 d hlo hhi
  · exact level_30 d hlo hhi
  · exact level_31 d hlo hhi
  · exact level_32 d hlo hhi
  · exact level_33 d hlo hhi
  · exact level_34 d hlo hhi
  · exact level_35 d hlo hhi
  · exact level_36 d hlo hhi
  · exact level_37 d hlo hhi
  · exact level_38 d hlo hhi
  · exact level_39 d hlo hhi
  · exact level_40 d hlo hhi
  · exact level_41 d hlo hhi
  · exact level_42 d hlo hhi
  · exact level_43 d hlo hhi
  · exact level_44 d hlo hhi
  · exact level_45 d hlo hhi
  · exact level_46 d hlo hhi
  · exact level_47 d hlo hhi
  · exact level_48 d hlo hhi
  · exact level_49 d hlo hhi
  · exact level_50 d hlo hhi
  · exact level_51 d hlo hhi
  · exact level_52 d hlo hhi
  · exact level_53 d hlo hhi
  · exact level_54 d hlo hhi
  · exact level_55 d hlo hhi
  · exact level_56 d hlo hhi
  · exact level_57 d hlo hhi
  · exact level_58 d hlo hhi
  · exact level_59 d hlo hhi
  · exact level_60 d hlo hhi

theorem finiteProof : OMA.R_OeisA160324_conjecture4_R1_H2_R1.H1 := by
  intro q hq d hd t
  obtain ⟨w, hb, hL, hR⟩ := finiteLevels q d.val hq hd d.isLt t.val t.isLt
  rw [tripleValue_eq d.val w] at hL hR
  exact ⟨⟨w.1, hb.1⟩, ⟨w.2.1, hb.2.1⟩, ⟨w.2.2, hb.2.2⟩, hL, hR⟩

end OMA.OeisA160324Finite

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H2_R1.H1 :=
  OMA.OeisA160324Finite.finiteProof
