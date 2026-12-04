import OMAReductions.R_opg_wide_partition_conjecture_R2

/-! A bounded-core reduction and a cyclic construction for an almost square block. -/

-- Credit: @Suaffeng

namespace GeneralWideExtension

open Finset

private def longRows (lengths : List ℕ) (threshold : ℕ) : Finset ℕ :=
  (range lengths.length).filter fun i => threshold ≤ lengths.getD i 0

theorem longRows_card (lengths : List ℕ) (threshold : ℕ) :
    (longRows lengths threshold).card = (lengths.filter fun k => threshold ≤ k).length := by
  induction lengths with
  | nil => simp [longRows]
  | cons k ks ih =>
    let tail := (longRows ks threshold).map ⟨Nat.succ, Nat.succ_injective⟩
    have htail : tail.card = (longRows ks threshold).card := card_map _
    have hzero : 0 ∉ tail := by simp [tail]
    by_cases hk : threshold ≤ k
    · have hset : longRows (k :: ks) threshold = insert 0 tail := by
        ext i
        cases i <;> simp [longRows, tail, hk]
      rw [hset, card_insert_of_notMem hzero, htail, ih]
      simp [hk]
    · have hset : longRows (k :: ks) threshold = tail := by
        ext i
        cases i <;> simp [longRows, tail, hk]
      rw [hset, htail, ih]
      simp [hk]

private theorem high_index {L : ℕ} (X : Finset (Fin L)) (hne : X.Nonempty) :
    ∃ c ∈ X, X.card ≤ c.val + 1 := by
  let c := X.max' hne
  have hsub : X ⊆ Iic c := fun j hj => mem_Iic.mpr (le_max' X j hj)
  refine ⟨c, max'_mem X hne, ?_⟩
  simpa only [Fin.card_Iic] using card_le_card hsub

theorem choose_row {L a : ℕ} {lengths : List ℕ} (T : ℕ → ℕ → ℕ)
    (rowBound : ∀ i j, j < lengths.getD i 0 → T i j ∈ Icc 1 (lengths.getD i 0))
    (rowInjective : ∀ i, Set.InjOn (T i) (Set.Iio (lengths.getD i 0)))
    (capacity : ∀ t, a < t → (longRows lengths t).card ≤ L - t)
    (hL : 2 * a ≤ L) :
    ∃ f : Fin L → Fin L, Function.Injective f ∧
      ∀ j i, j.val < lengths.getD i 0 → T i j.val ≠ (f j).val + 1 := by
  classical
  let allowed (j : Fin L) := univ.filter fun s : Fin L =>
    ∀ i, j.val < lengths.getD i 0 → T i j.val ≠ s.val + 1
  have hall (X : Finset (Fin L)) : X.card ≤ (X.biUnion allowed).card := by
    by_contra! hfail
    let Y : Finset (Fin L) := univ \ X.biUnion allowed
    have hsize : Y.card = L - (X.biUnion allowed).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hXmax : X.card ≤ L := by simpa using X.card_le_univ
    have hlarge : L < X.card + Y.card := by omega
    have hX : X.Nonempty := card_pos.mp (by omega)
    have hY : Y.Nonempty := card_pos.mp (by omega)
    have occupied {j s : Fin L} (hj : j ∈ X) (hs : s ∈ Y) :
        ∃ i, j.val < lengths.getD i 0 ∧ T i j.val = s.val + 1 := by
      by_contra! habs
      have hmem : s ∈ allowed j := mem_filter.mpr ⟨mem_univ _, habs⟩
      exact (mem_sdiff.mp hs).2 (mem_biUnion.mpr ⟨j, hj, hmem⟩)
    have rowIndex {i j : ℕ} (h : j < lengths.getD i 0) : i ∈ range lengths.length := by
      rw [mem_range]
      by_contra! hle
      have hz : lengths.getD i 0 = 0 := List.getD_eq_default _ _ hle
      omega
    obtain ⟨c, hc, hcmax⟩ := high_index X hX
    obtain ⟨d, hd, hdmax⟩ := high_index Y hY
    let rowOfSymbol (s : Y) := Classical.choose (occupied hc s.property)
    have hrSym (s : Y) := Classical.choose_spec (occupied hc s.property)
    let rowsForColumn (s : Y) : longRows lengths (c.val + 1) :=
      ⟨rowOfSymbol s, mem_filter.mpr ⟨rowIndex (hrSym s).1, by
        exact (hrSym s).1⟩⟩
    have injS : Function.Injective rowsForColumn := by
      intro s t hst
      have hid : rowOfSymbol s = rowOfSymbol t := congrArg Subtype.val hst
      have hs := (hrSym s).2
      have ht := (hrSym t).2
      change T (rowOfSymbol s) c.val = s.val.val + 1 at hs
      change T (rowOfSymbol t) c.val = t.val.val + 1 at ht
      rw [hid, ht] at hs
      exact Subtype.ext (Fin.ext (by omega))
    have hcapY (hcA : a < c.val + 1) : Y.card ≤ L - (c.val + 1) := by
      have hinj : Y.card ≤ (longRows lengths (c.val + 1)).card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective rowsForColumn injS
      exact hinj.trans (capacity (c.val + 1) hcA)
    let rowOfColumn (j : X) := Classical.choose (occupied j.property hd)
    have hrCol (j : X) := Classical.choose_spec (occupied j.property hd)
    let rowsForSymbol (j : X) : longRows lengths (d.val + 1) := by
      refine ⟨rowOfColumn j, mem_filter.mpr ⟨rowIndex (hrCol j).1, ?_⟩⟩
      have h := (mem_Icc.mp (rowBound _ _ (hrCol j).1)).2
      rwa [(hrCol j).2] at h
    have injC : Function.Injective rowsForSymbol := by
      intro j k hjk
      have hid : rowOfColumn j = rowOfColumn k := congrArg Subtype.val hjk
      have hj := hrCol j
      have hk := hrCol k
      change j.val.val < lengths.getD (rowOfColumn j) 0 ∧
        T (rowOfColumn j) j.val.val = d.val + 1 at hj
      change k.val.val < lengths.getD (rowOfColumn k) 0 ∧
        T (rowOfColumn k) k.val.val = d.val + 1 at hk
      rw [← hid] at hk
      exact Subtype.ext (Fin.ext (rowInjective (rowOfColumn j) hj.1 hk.1 (hj.2.trans hk.2.symm)))
    have hcapX (hdA : a < d.val + 1) : X.card ≤ L - (d.val + 1) := by
      have hinj : X.card ≤ (longRows lengths (d.val + 1)).card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective rowsForSymbol injC
      exact hinj.trans (capacity (d.val + 1) hdA)
    have hcA : c.val + 1 ≤ a := by
      by_contra! hca
      have := hcapY hca
      have := c.isLt
      omega
    have hdA : d.val + 1 ≤ a := by
      by_contra! hda
      have := hcapX hda
      have := d.isLt
      omega
    omega
  obtain ⟨f, hf, hallowed⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨f, hf, fun j => (mem_filter.mp (hallowed j)).2⟩

theorem count_capacity (lam : Multiset ℕ) (a L t : ℕ) (ht : a < t)
    (hlt : ∀ b ∈ lam, b < L) (hrest : ∀ b > a, lam.count b ≤ 1) :
    (lam.filter fun b => t ≤ b).card ≤ L - t := by
  classical
  have hsub : (lam.filter fun b => t ≤ b) ≤ (Ico t L : Finset ℕ).val := by
    apply Multiset.le_iff_count.mpr
    intro b
    by_cases hb : b ∈ lam
    · by_cases hbT : t ≤ b
      · rw [Multiset.count_filter_of_pos hbT,
          Multiset.count_eq_one_of_mem (Ico t L).nodup (mem_Ico.mpr ⟨hbT, hlt b hb⟩)]
        exact hrest b (ht.trans_le hbT)
      · simp [hbT]
    · simp [Multiset.count_filter, Multiset.count_eq_zero_of_notMem hb]
  have hc : (lam.filter fun b => t ≤ b).card ≤ (Ico t L).card := Multiset.card_le_card hsub
  rwa [Nat.card_Ico] at hc
open OMA.S_opg_wide_partition_conjecture
open Finset

theorem add_large_top {lam : Multiset ℕ} {a L : ℕ} (hL : 2 * a ≤ L)
    (hlt : ∀ b ∈ lam, b < L) (hrest : ∀ b > a, lam.count b ≤ 1)
    (latin : IsLatin lam) : IsLatin (L ::ₘ lam) := by
  classical
  obtain ⟨T, hrow, hcol⟩ := latin
  have capacity (t : ℕ) (ht : a < t) : (longRows (sortedParts lam) t).card ≤ L - t := by
    rw [longRows_card]
    change (↑((sortedParts lam).filter fun b => t ≤ b) : Multiset ℕ).card ≤ _
    rw [← Multiset.filter_coe, sortedParts, Multiset.sort_eq]
    exact count_capacity lam a L t ht hlt hrest
  obtain ⟨f, hf, hfree⟩ := choose_row T
    (fun i j => (hrow i).1 j) (fun i => (hrow i).2) capacity hL
  let new : ℕ → ℕ → ℕ
    | 0, j => if hj : j < L then (f ⟨j, hj⟩).val + 1 else 0
    | i + 1, j => T i j
  have hsorted : sortedParts (L ::ₘ lam) = L :: sortedParts lam :=
    Multiset.sort_cons L lam (· ≥ ·) (fun b hb => (hlt b hb).le)
  have htop : rowLen (L ::ₘ lam) 0 = L := by simp [rowLen, hsorted]
  have hold (i : ℕ) : rowLen (L ::ₘ lam) (i + 1) = rowLen lam i := by
    simp [rowLen, hsorted]
  refine ⟨new, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      rw [htop]
      constructor
      · intro j hj
        simp only [new, dif_pos hj, mem_Icc]
        exact ⟨by omega, (f ⟨j, hj⟩).isLt⟩
      · intro j hj k hk heq
        have hj' : j < L := hj
        have hk' : k < L := hk
        simp only [new, dif_pos hj', dif_pos hk'] at heq
        exact congrArg Fin.val (hf (Fin.ext (Nat.add_right_cancel heq)))
    | succ i =>
      rw [hold]
      exact hrow i
  · intro i i' j hne hj hj'
    cases i with
    | zero =>
      cases i' with
      | zero => exact (hne rfl).elim
      | succ i' =>
        rw [htop] at hj
        rw [hold] at hj'
        simpa [new, hj, ne_comm] using hfree ⟨j, hj⟩ i' hj'
    | succ i =>
      cases i' with
      | zero =>
        rw [hold] at hj
        rw [htop] at hj'
        simpa [new, hj'] using hfree ⟨j, hj'⟩ i hj
      | succ i' =>
        rw [hold] at hj hj'
        exact hcol i i' j (fun h => hne (congrArg Nat.succ h)) hj hj'

theorem extend_truncation (lam : Multiset ℕ) (a : ℕ) (ha : 0 < a)
    (hrest : ∀ b > a, lam.count b ≤ 1)
    (core : IsLatin (lam.filter (· < 2 * a))) : IsLatin lam := by
  classical
  generalize hs : lam.card = n
  induction n using Nat.strong_induction_on generalizing lam with
  | h n ih =>
    by_cases small : ∀ b ∈ lam, b < 2 * a
    · simpa only [Multiset.filter_eq_self.mpr small] using core
    · push Not at small
      obtain ⟨b, hb, hba⟩ := small
      have hnonempty : lam.toFinset.Nonempty := ⟨b, Multiset.mem_toFinset.mpr hb⟩
      let L := lam.toFinset.max' hnonempty
      have hL : 2 * a ≤ L := hba.trans (Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hb))
      have hLmem : L ∈ lam := Multiset.mem_toFinset.mp (Finset.max'_mem _ hnonempty)
      have hcountL : lam.count L = 1 := by
        have h1 := hrest L (by omega)
        have h2 := Multiset.count_pos.mpr hLmem
        omega
      let sub := lam.erase L
      have hsub : sub ≤ lam := Multiset.erase_le _ _
      have subother (b : ℕ) (hb : b > a) : sub.count b ≤ 1 :=
        ((Multiset.le_iff_count.mp hsub) b).trans (hrest b hb)
      have hcard : sub.card < n := by
        dsimp [sub]
        rw [← hs]
        exact Multiset.card_erase_lt_of_mem hLmem
      have hless (b : ℕ) (hb : b ∈ sub) : b < L := by
        have hle : b ≤ L := Finset.le_max' _ _
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hsub hb))
        apply lt_of_le_of_ne hle
        intro he
        subst b
        have hpos := Multiset.count_pos.mpr hb
        simp [sub, hcountL] at hpos
      have hexpand : L ::ₘ sub = lam := Multiset.cons_erase hLmem
      have heq : sub.filter (· < 2 * a) = lam.filter (· < 2 * a) := by
        conv_rhs => rw [← hexpand, Multiset.filter_cons_of_neg (p := (· < 2 * a)) (a := L) sub (Nat.not_lt.mpr hL)]
      have hl := ih sub.card hcard sub subother (heq.symm ▸ core) rfl
      rw [← hexpand]
      exact add_large_top hL hless subother hl

end GeneralWideExtension

namespace WideNearSquare

open OMA.S_opg_wide_partition_conjecture
open Finset

private theorem sum_columns (m : Multiset ℕ) (k : ℕ) :
    (∑ j ∈ range k, m.countP (fun p => j < p)) = (m.map (min k)).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have hcard : (∑ j ∈ range k, if j < p then 1 else 0) = min k p := by
      rw [← sum_filter]
      have hfilter : (range k).filter (· < p) = range (min k p) := by
        ext j
        simp
      simp [hfilter]
    rw [← hcard, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases h : j < p <;> simp [h, Nat.add_comm]

private theorem conjugate_prefix_sum (m : Multiset ℕ) {k : ℕ} (hk : k ≤ m.sup) :
    ((conjugate m).take k).sum = (m.map (min k)).sum := by
  classical
  rw [conjugate, ← List.map_take, List.take_range, min_eq_left hk, ← sum_columns]
  rfl

private theorem sum_take_le (l : List ℕ) (a : ℕ) :
    (l.take a).sum ≤ a * a + (l.map (· - a)).sum := by
  let t := l.take a
  have hpoint : t.sum ≤ (t.map fun x => a + (x - a)).sum := by
    simpa using List.sum_le_sum (l := t) (f := id) (g := fun x => a + (x - a))
      (fun x _ => by dsimp [id]; omega)
  rw [List.sum_map_add] at hpoint
  have hcard : (t.map fun _ => a).sum ≤ a * a := by
    rw [List.map_const', List.sum_replicate_nat]
    exact Nat.mul_le_mul_right a (by simp [t])
  have hrest : (t.map (· - a)).sum ≤ (l.map (· - a)).sum := by
    dsimp [t]
    rw [List.map_take]
    exact (List.take_sublist a (l.map (· - a))).sum_le_sum (by simp)
  change t.sum ≤ _
  omega

private theorem first_column (m : Multiset ℕ) (pos : ∀ l ∈ m, 0 < l)
    (hdom : Dominates (sortedParts m) (conjugate m)) : m.card ≤ m.sup := by
  classical
  by_cases hempty : m = 0
  · simp [hempty]
  obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hempty
  have hsup : 1 ≤ m.sup := (pos l hl).trans_le (Multiset.le_sup hl)
  have h := hdom 1
  rw [conjugate_prefix_sum m hsup] at h
  have heq : m.map (min 1) = m.map (fun _ => 1) := by
    apply Multiset.map_congr rfl
    intro y hy
    exact min_eq_left (pos y hy)
  simp [heq] at h
  have hr : ((sortedParts m).take 1).sum ≤ m.sup := by
    cases hs : sortedParts m with
    | nil => simp
    | cons l tail =>
      have hm : l ∈ sortedParts m := by simp [hs]
      simpa using Multiset.le_sup (s := m) ((Multiset.mem_sort (· ≥ ·)).mp hm)
  exact h.trans hr

theorem split_rows (m : Multiset ℕ) (a : ℕ) :
    m.filter (· < a) + Multiset.replicate (m.count a) a + m.filter (a < ·) = m := by
  classical
  rw [← Multiset.filter_eq']
  have hge : m.filter (· = a) + m.filter (a < ·) = m.filter (fun l => ¬ l < a) := by
    apply Multiset.ext.mpr
    intro l
    simp only [Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy l a with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne', not_lt_of_ge h.le]
  rw [add_assoc, hge, Multiset.filter_add_not]

theorem sorted_split (m : Multiset ℕ) (a : ℕ) (hcount : m.count a = a - 1) :
    sortedParts m = sortedParts (m.filter (a < ·)) ++ List.replicate (a - 1) a ++
      sortedParts (m.filter (· < a)) := by
  classical
  let long := m.filter (a < ·)
  let short := m.filter (· < a)
  let mid := List.replicate (a - 1) a
  change sortedParts m = sortedParts long ++ mid ++ sortedParts short
  have hperm : (sortedParts m).Perm (sortedParts long ++ mid ++ sortedParts short) := by
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add, sortedParts, Multiset.sort_eq, mid, Multiset.coe_replicate]
    calc
      m = short + Multiset.replicate (a - 1) a + long := by
        simpa [long, short, hcount] using (split_rows m a).symm
      _ = _ := by ac_rfl
  apply hperm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _)
  have hlong (l : ℕ) (hl : l ∈ sortedParts long) : a < l :=
    (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hl)).2
  have hshort (l : ℕ) (hl : l ∈ sortedParts short) : l < a :=
    (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hl)).2
  have hmid (l : ℕ) (hl : l ∈ mid) : l = a := List.eq_of_mem_replicate hl
  have hmidsorted : mid.Pairwise (· ≥ ·) := by
    dsimp [mid]
    generalize a - 1 = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      exact ⟨fun l hl => (List.eq_of_mem_replicate hl).le, ih⟩
  refine List.pairwise_append.mpr ⟨?_, Multiset.pairwise_sort _ _, ?_⟩
  · refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, hmidsorted, ?_⟩
    intro l hl k hk
    rw [hmid k hk]
    exact (hlong l hl).le
  · intro l hl k hk
    rcases List.mem_append.mp hl with hl | hl
    · exact (hshort k hk).le.trans (hlong l hl).le
    · rw [hmid l hl]
      exact (hshort k hk).le

theorem short_card (m : Multiset ℕ) (a : ℕ) (ha : 2 ≤ a)
    (pos : ∀ l ∈ m, 0 < l) (hcount : m.count a = a - 1) (wide : IsWide m) :
    (m.filter (· < a)).card ≤ 1 := by
  classical
  let ms := m.filter (· ≤ a)
  have hsub : ms ≤ m := Multiset.filter_le _ _
  have hwidth : ms.sup ≤ a := Multiset.sup_le.mpr fun l hl => (Multiset.mem_filter.mp hl).2
  have hh := (first_column ms (fun l hl => pos l (Multiset.mem_of_le hsub hl)) (wide ms hsub)).trans hwidth
  have hsplit : ms = m.filter (· < a) + Multiset.replicate (m.count a) a := by
    rw [← Multiset.filter_eq']
    apply Multiset.ext.mpr
    intro l
    dsimp [ms]
    simp only [Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy l a with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [h.ne', not_lt_of_ge h.le, not_le_of_gt h]
  rw [hsplit, Multiset.card_add, Multiset.card_replicate, hcount] at hh
  omega

theorem capacity (m : Multiset ℕ) (a : ℕ) (ha : 2 ≤ a)
    (pos : ∀ l ∈ m, 0 < l) (small : ∀ l ∈ m, l < 2 * a)
    (hcount : m.count a = a - 1) (wide : IsWide m) :
    (m.filter (· < a)).card ≤ 1 ∧
      ((m.filter (a < ·)).map fun l => 2 * a - l).sum + (m.filter (· < a)).sum ≤ a := by
  classical
  refine ⟨short_card m a ha pos hcount wide, ?_⟩
  let s := m.filter (· < a)
  let r := Multiset.replicate (m.count a) a
  let t := m.filter (a < ·)
  have hm : s + r + t = m := split_rows m a
  have hamem : a ∈ m := Multiset.count_pos.mp (by omega)
  have hmajor := wide m (le_refl m) a
  rw [conjugate_prefix_sum m (Multiset.le_sup hamem)] at hmajor
  have hconst1 : s.map (min a) = s := by
    conv_rhs => rw [← Multiset.map_id s]
    apply Multiset.map_congr rfl
    intro l hl
    exact min_eq_right (Multiset.mem_filter.mp hl).2.le
  have hconst2 : (r.map (min a)).sum = a * (a - 1) := by
    simp [r, hcount, Nat.mul_comm]
  have hconst3 : (t.map (min a)).sum = a * t.card := by
    have heq : t.map (min a) = t.map (fun _ => a) := by
      apply Multiset.map_congr rfl
      intro l hl
      exact min_eq_left (Multiset.mem_filter.mp hl).2.le
    simp [heq, Nat.mul_comm]
  have hc : (m.map (min a)).sum = s.sum + a * (a - 1) + a * t.card := by
    rw [← hm, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      hconst1, hconst2, hconst3]
  have hx1 : (s.map (· - a)).sum = 0 := by
    have heq : s.map (· - a) = s.map (fun _ => 0) := by
      apply Multiset.map_congr rfl
      intro l hl
      exact Nat.sub_eq_zero_of_le (Multiset.mem_filter.mp hl).2.le
    simp [heq]
  have hx2 : (r.map (· - a)).sum = 0 := by simp [r]
  have hx : (m.map (· - a)).sum = (t.map (· - a)).sum := by
    rw [← hm, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hx1, hx2]
    simp
  have htop := sum_take_le (sortedParts m) a
  change ((sortedParts m).take a).sum ≤ a * a +
    ((↑(sortedParts m) : Multiset ℕ).map (· - a)).sum at htop
  rw [sortedParts, Multiset.sort_eq, hx] at htop
  have hbound := hmajor.trans htop
  rw [hc] at hbound
  have hdt : (t.map (· - a)).sum + (t.map fun l => 2 * a - l).sum = a * t.card := by
    rw [← Multiset.sum_map_add]
    have heq : t.map (fun l => (l - a) + (2 * a - l)) = t.map (fun _ => a) := by
      apply Multiset.map_congr rfl
      intro l hl
      have h := Multiset.mem_filter.mp hl
      have hh := small l h.1
      omega
    rw [heq]
    simp [Nat.mul_comm]
  have haa : a * (a - 1) + a = a * a := by
    calc
      a * (a - 1) + a = a * (a - 1) + a * 1 := by rw [Nat.mul_one]
      _ = a * (a - 1 + 1) := (Nat.mul_add _ _ _).symm
      _ = a * a := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  change (t.map fun l => 2 * a - l).sum + s.sum ≤ a
  omega

theorem classify_short (m : Multiset ℕ) (a : ℕ)
    (pos : ∀ l ∈ m, 0 < l) (hshort : (m.filter (· < a)).card ≤ 1) :
    m.filter (· < a) = 0 ∨ ∃ b, 0 < b ∧ b < a ∧ m.filter (· < a) = {b} := by
  by_cases hempty : m.filter (· < a) = 0
  · exact Or.inl hempty
  have hcard : (m.filter (· < a)).card = 1 := by
    have hne : (m.filter (· < a)).card ≠ 0 := fun h => hempty (Multiset.card_eq_zero.mp h)
    omega
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hcard
  have hmem : b ∈ m.filter (· < a) := by simp [hb]
  have hh := Multiset.mem_filter.mp hmem
  exact Or.inr ⟨b, pos b hh.1, hh.2, hb⟩

end WideNearSquare

namespace WideNearSquare

open OMA.S_opg_wide_partition_conjecture
open Finset

private theorem square_core (m : Multiset ℕ) (a : ℕ) (ha : 0 < a)
    (positive : ∀ b ∈ m, 0 < b) (small : ∀ b ∈ m, b < 2 * a)
    (wide : IsWide m) (hcount : m.count a = a) : IsLatin m := by
  classical
  have only_a (b : ℕ) (hb : b ∈ m) : b = a := by
    by_contra hba
    let q := b ::ₘ Multiset.replicate a a
    have hrep : Multiset.replicate a a ≤ m.erase b := by
      apply Multiset.le_count_iff_replicate_le.mp
      rw [Multiset.count_erase_of_ne (Ne.symm hba), hcount]
    have hsub : q ≤ m :=
      (Multiset.cons_le_cons b hrep).trans_eq (Multiset.cons_erase hb)
    have hqpos (l : ℕ) (hl : l ∈ q) : 0 < l := positive l (Multiset.mem_of_le hsub hl)
    have hdom := wide q hsub
    by_cases hlt : b < a
    · have hsup : q.sup ≤ a := by
        apply Multiset.sup_le.mpr
        intro l hl
        rcases Multiset.mem_cons.mp hl with rfl | hl
        · exact hlt.le
        · exact (Multiset.eq_of_mem_replicate hl).le
      have h := (first_column q hqpos hdom).trans hsup
      simp only [q, Multiset.card_cons, Multiset.card_replicate] at h
      omega
    · have hab : a ≤ b := by omega
      have hsup : a ≤ q.sup :=
        Multiset.le_sup (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨ha.ne.symm, rfl⟩))
      have hcol := hdom a
      rw [conjugate_prefix_sum q hsup] at hcol
      have hsum : (q.map (min a)).sum = a + a * a := by
        rw [show q = b ::ₘ Multiset.replicate a a from rfl, Multiset.map_cons,
          Multiset.sum_cons, Multiset.map_replicate, min_eq_left hab, min_self]
        change a + (List.replicate a a).sum = _
        rw [List.sum_replicate_nat]
      rw [hsum] at hcol
      have hrow := sum_take_le (sortedParts q) a
      have hexcess : ((sortedParts q).map (· - a)).sum = b - a := by
        change ((↑((sortedParts q).map (· - a)) : Multiset ℕ).sum) = _
        rw [← Multiset.map_coe, sortedParts, Multiset.sort_eq]
        simp [q, Multiset.map_replicate]
      rw [hexcess] at hrow
      have hsmall := small b hb
      omega
  have hm : m = Multiset.replicate a a := by
    apply Multiset.ext.mpr
    intro b
    by_cases hba : b = a
    · subst b
      simpa using hcount
    · rw [Multiset.count_eq_zero_of_notMem (fun hb => hba (only_a b hb))]
      simp [Multiset.count_replicate, (Ne.symm hba)]
  have hsorted : sortedParts m = List.replicate a a := by
    rw [hm, sortedParts, ← Multiset.coe_replicate, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (List.pairwise_replicate.mpr (Or.inr le_rfl))
  have row_length (i : ℕ) : rowLen m i = if i < a then a else 0 := by
    rw [rowLen, hsorted]
    by_cases hi : i < a
    · rw [if_pos hi]
      exact List.getD_replicate a hi
    · rw [if_neg hi]
      exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
  have active {i j : ℕ} (hj : j < rowLen m i) : i < a ∧ j < a := by
    rw [row_length] at hj
    by_cases hi : i < a
    · exact ⟨hi, by simpa [hi] using hj⟩
    · simp [hi] at hj
  let T (i j : ℕ) : ℕ := if i + j < a then i + j + 1 else i + j - a + 1
  refine ⟨T, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      obtain ⟨hi, hj'⟩ := active hj
      rw [row_length, if_pos hi, mem_Icc]
      dsimp [T]
      split <;> omega
    · intro j hj k hk heq
      obtain ⟨hi, hj'⟩ := active hj
      obtain ⟨_, hk'⟩ := active hk
      dsimp [T] at heq
      by_cases hjt : i + j < a <;> by_cases hkt : i + k < a <;>
        simp only [hjt, hkt, if_true, if_false] at heq <;> omega
  · intro i i' j hii hj hj' heq
    obtain ⟨hi, hj⟩ := active hj
    obtain ⟨hi', _⟩ := active hj'
    dsimp [T] at heq
    by_cases hit : i + j < a <;> by_cases hi't : i' + j < a <;>
      simp only [hit, hi't, if_true, if_false] at heq <;> omega

end WideNearSquare

/-! A cyclic filling for a square missing one row, with short and long rows added. -/

namespace NearSquareTableau

open Finset

private def forward (a e k : ℕ) : ℕ :=
  if e + k < a then e + k else e + k - a

private def backward (a e c : ℕ) : ℕ :=
  if e ≤ c then c - e else a - e + c

private lemma forward_lt {a e k : ℕ} (he : e ≤ a) (hk : k < a) :
    forward a e k < a := by
  unfold forward
  split <;> omega

private lemma forward_inj_left {a e₁ e₂ k : ℕ}
    (he₁ : 0 < e₁) (le₁ : e₁ ≤ a) (he₂ : 0 < e₂) (le₂ : e₂ ≤ a) (_hk : k < a)
    (h : forward a e₁ k = forward a e₂ k) : e₁ = e₂ := by
  unfold forward at h
  split at h <;> split at h <;> omega

private lemma forward_inj_right {a e k₁ k₂ : ℕ}
    (_he : e ≤ a) (hk₁ : k₁ < a) (hk₂ : k₂ < a)
    (h : forward a e k₁ = forward a e k₂) : k₁ = k₂ := by
  unfold forward at h
  split at h <;> split at h <;> omega

private lemma forward_ne_self {a e k : ℕ} (he : 0 < e) (ha : e < a) (_hk : k < a) :
    forward a e k ≠ k := by
  unfold forward
  split <;> omega

private lemma backward_inj_left {a e₁ e₂ c : ℕ}
    (he₁ : 0 < e₁) (le₁ : e₁ ≤ a) (he₂ : 0 < e₂) (le₂ : e₂ ≤ a) (_hc : c < a)
    (h : backward a e₁ c = backward a e₂ c) : e₁ = e₂ := by
  unfold backward at h
  split at h <;> split at h <;> omega

private lemma forward_backward {a e c : ℕ} (he : e ≤ a) (hc : c < a) :
    forward a e (backward a e c) = c := by
  unfold backward forward
  split <;> split <;> omega

private lemma backward_forward {a e k : ℕ} (he : e ≤ a) (hk : k < a) :
    backward a e (forward a e k) = k := by
  unfold backward forward
  split <;> split <;> omega

private def longRow (a first last c : ℕ) : ℕ :=
  if c < a then
    if first ≤ c ∧ c < last then c else a + backward a last c
  else forward a last (c - a)

private lemma complement_distance {a first last x c : ℕ}
    (_hfirst : first < last) (hlast : last ≤ a) (hsize : last + x = first + a)
    (hc : c < a) (hnot : ¬ (first ≤ c ∧ c < last)) :
    backward a last c < x := by
  unfold backward
  split <;> omega

private lemma distance_complement {a first last x k : ℕ}
    (_hfirst : first < last) (_hlast : last ≤ a) (hsize : last + x = first + a)
    (hk : k < x) :
    ¬ (first ≤ forward a last k ∧ forward a last k < last) := by
  unfold forward
  split <;> omega

private lemma longRow_lt {a first last x c : ℕ} (hfirst : first < last)
    (hlast : last ≤ a) (hsize : last + x = first + a) (hc : c < a + x) :
    longRow a first last c < a + x := by
  unfold longRow
  split
  · rename_i hca
    split
    · omega
    · rename_i hnot
      exact Nat.add_lt_add_left (complement_distance hfirst hlast hsize hca hnot) a
  · exact (forward_lt hlast (by omega)).trans_le (Nat.le_add_right a x)

private lemma longRow_involution {a first last x c : ℕ} (hfirst : first < last)
    (hlast : last ≤ a) (hsize : last + x = first + a) (hc : c < a + x) :
    longRow a first last (longRow a first last c) = c := by
  by_cases hca : c < a
  · by_cases hmem : first ≤ c ∧ c < last
    · simp [longRow, hca, hmem]
    · have hnot : ¬ a + backward a last c < a := by omega
      simp only [longRow, hca, hmem, hnot, if_true, if_false, Nat.add_sub_cancel_left]
      exact forward_backward hlast hca
  · have hk : c - a < x := by omega
    have hg : forward a last (c - a) < a := forward_lt hlast (by omega)
    have hng := distance_complement hfirst hlast hsize hk
    simp only [longRow, hca, if_false, hg, if_true, hng]
    rw [backward_forward hlast (by omega), Nat.add_sub_of_le (Nat.le_of_not_gt hca)]

private lemma longRows_ne {a first₁ last₁ first₂ last₂ c : ℕ}
    (hf₁ : first₁ < last₁) (hf₂ : first₂ < last₂)
    (hd : last₁ ≤ first₂) (hl₂ : last₂ ≤ a) (hc : c < 2 * a) :
    longRow a first₁ last₁ c ≠ longRow a first₂ last₂ c := by
  unfold longRow
  by_cases hca : c < a
  · simp only [if_pos hca]
    by_cases h₁ : first₁ ≤ c ∧ c < last₁
    · have h₂ : ¬ (first₂ ≤ c ∧ c < last₂) := by omega
      simp only [if_pos h₁, if_neg h₂]
      omega
    · by_cases h₂ : first₂ ≤ c ∧ c < last₂
      · simp only [if_neg h₁, if_pos h₂]
        omega
      · simp only [if_neg h₁, if_neg h₂]
        intro h
        have := backward_inj_left (by omega) (by omega) (by omega) hl₂ hca (Nat.add_left_cancel h)
        omega
  · simp only [if_neg hca]
    intro h
    have := forward_inj_left (by omega) (by omega) (by omega) hl₂ (by omega) h
    omega

private lemma edge_monotone (a b : ℕ) (x : ℕ → ℕ) :
    Monotone (fun i => b + ∑ j ∈ range i, (a - x j)) := by
  intro i j hij
  exact Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun _ _ _ => Nat.zero_le _)) b

theorem construct_rows (a b s : ℕ) (x : ℕ → ℕ) (ha : 2 ≤ a) (hb : b < a)
    (hx : ∀ i < s, 0 < x i ∧ x i < a)
    (hbudget : b + ∑ j ∈ range s, (a - x j) ≤ a) :
    let rowLen := fun i : ℕ =>
      if i < s then a + x i else if i < s + (a - 1) then a else
        if i = s + (a - 1) then b else 0
    ∃ T : ℕ → ℕ → ℕ,
      (∀ i, (∀ j < rowLen i, T i j ∈ Finset.Icc 1 (rowLen i)) ∧
        Set.InjOn (T i) (Set.Iio (rowLen i))) ∧
        ∀ i i' j, i ≠ i' → j < rowLen i → j < rowLen i' → T i j ≠ T i' j := by
  let edge := fun i => b + ∑ j ∈ range i, (a - x j)
  have hemono : Monotone edge := edge_monotone a b x
  have hedge {i : ℕ} : edge (i + 1) = edge i + (a - x i) := by
    dsimp [edge]
    rw [Finset.sum_range_succ, Nat.add_assoc]
  have herange {i : ℕ} (hi : i < s) :
      edge i < edge (i+1) ∧ edge (i+1) ≤ a ∧ edge (i+1) + x i = edge i + a := by
    have h := hx i hi
    have ht := hedge (i := i)
    have hle : edge (i+1) ≤ a := (hemono (by omega)).trans hbudget
    omega
  have hstart (i : ℕ) : b ≤ edge i := Nat.le_add_right _ _
  let f := fun i c =>
    if i < s then longRow a (edge i) (edge (i+1)) c else
      if i < s + (a - 1) then forward a (i - s + 1) c else c
  refine ⟨fun i j => f i j + 1, ?_, ?_⟩
  · intro i
    by_cases hi : i < s
    · obtain ⟨hl,hu,hs⟩ := herange hi
      simp only [hi, if_true, f]
      refine ⟨fun j hj => Finset.mem_Icc.mpr
        ⟨Nat.succ_pos _, longRow_lt hl hu hs hj⟩, ?_⟩
      intro c hc d hd heq
      have e : longRow a (edge i) (edge (i+1)) c =
          longRow a (edge i) (edge (i+1)) d := Nat.add_right_cancel heq
      exact (longRow_involution hl hu hs hc).symm.trans
        ((congrArg (longRow a (edge i) (edge (i+1))) e).trans
          (longRow_involution hl hu hs hd))
    · by_cases hm : i < s + (a - 1)
      · have hshift : i - s + 1 ≤ a := by omega
        simp only [hi, if_false, hm, if_true, f]
        refine ⟨fun j hj => Finset.mem_Icc.mpr
          ⟨Nat.succ_pos _, forward_lt hshift hj⟩, ?_⟩
        intro c hc d hd e
        exact forward_inj_right hshift hc hd (Nat.add_right_cancel e)
      · simp only [hi, if_false, hm, f]
        exact ⟨fun j hj => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hj⟩,
          fun _ _ _ _ h => Nat.add_right_cancel h⟩
  · have ordered (i i' c : ℕ) (hindex : i < i')
        (hc : c < (if i < s then a + x i else if i < s + (a - 1) then a else
          if i = s + (a - 1) then b else 0))
        (hc' : c < (if i' < s then a + x i' else if i' < s + (a - 1) then a else
          if i' = s + (a - 1) then b else 0)) : f i c ≠ f i' c := by
      by_cases hi' : i' < s
      · have hi : i < s := hindex.trans hi'
        simp only [f, hi', hi, if_true]
        have hiw := hx i hi
        have hca : c < 2 * a := by simp only [hi, if_true] at hc; omega
        exact longRows_ne (herange hi).1 (herange hi').1
          (hemono (by omega)) (herange hi').2.1 hca
      · by_cases hm' : i' < s + (a - 1)
        · simp only [hi', if_false, hm', if_true] at hc'
          by_cases hi : i < s
          · simp only [f, hi, hi', if_true, if_false, hm', longRow, hc']
            split
            · exact (forward_ne_self (by omega) (by omega) hc').symm
            · have h := forward_lt (show i' - s + 1 ≤ a by omega) hc'
              omega
          · have hm : i < s + (a - 1) := hindex.trans hm'
            simp only [f, hi, hi', if_false, if_true, hm, hm']
            intro h
            have := forward_inj_left (by omega) (by omega) (by omega) (by omega) hc' h
            omega
        · have hlast : i' = s + (a - 1) := by
            simp only [hi', hm', if_false] at hc'
            split at hc' <;> omega
          have hcb : c < b := by simpa [hi', hm', hlast] using hc'
          have hca : c < a := hcb.trans hb
          by_cases hi : i < s
          · have hns : ¬ (edge i ≤ c ∧ c < edge (i + 1)) := by
              have := hstart i
              omega
            simp only [f, hi, hi', if_false, if_true, hm', longRow, hca, hns]
            omega
          · have hm : i < s + (a - 1) := by omega
            simp only [f, hi, hi', if_false, if_true, hm, hm']
            exact forward_ne_self (by omega) (by omega) hca
    intro i i' j hne hj hj' e
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ordered i i' j hlt hj hj' (Nat.add_right_cancel e)
    · exact ordered i' i j hgt hj' hj (Nat.add_right_cancel e.symm)

end NearSquareTableau

/-! Translate the cyclic row construction to the platform's sorted-partition representation. -/

namespace NearSquareTableau

open Finset OMA.S_opg_wide_partition_conjecture

private lemma sum_width_deficits (a : ℕ) (rows : List ℕ) :
    (rows.map (fun L => 2 * a - L)).sum =
      ∑ i ∈ range rows.length, (2 * a - rows.getD i 0) := by
  induction rows with
  | nil => simp
  | cons L rows ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, Nat.add_comm]

private lemma line_length (a b : ℕ) (rows : List ℕ)
    (hi : ∀ L ∈ rows, a < L) (i : ℕ) :
    (rows ++ (List.replicate (a - 1) a ++ if b = 0 then [] else [b])).getD i 0 =
      if i < rows.length then a + (rows.getD i 0 - a) else
        if i < rows.length + (a - 1) then a else
          if i = rows.length + (a - 1) then b else 0 := by
  by_cases h : i < rows.length
  · rw [List.getD_append _ _ _ _ h, if_pos h]
    have hmem : rows.getD i 0 ∈ rows := by
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    have hwidth := hi _ hmem
    omega
  · rw [if_neg h, List.getD_append_right _ _ _ _ (by omega)]
    by_cases hmid : i < rows.length + (a - 1)
    · rw [if_pos hmid, List.getD_append _ _ _ _ (by simp; omega)]
      exact List.getD_replicate a (by omega)
    · rw [if_neg hmid, List.getD_append_right _ _ _ _ (by simp; omega),
        List.length_replicate]
      by_cases hend : i = rows.length + (a - 1)
      · have ho : i - rows.length - (a - 1) = 0 := by omega
        rw [if_pos hend, ho]
        by_cases hzero : b = 0 <;> simp [hzero]
      · have ho : 1 ≤ i - rows.length - (a - 1) := by omega
        rw [if_neg hend]
        exact List.getD_eq_default _ _
          (by
            split
            · simp
            · simpa only [List.length_singleton] using ho)

theorem latin_of_layout (lam : Multiset ℕ) (a b : ℕ) (rows : List ℕ)
    (ha : 2 ≤ a) (hb : b < a) (hr : ∀ L ∈ rows, a < L ∧ L < 2 * a)
    (hbounds : (rows.map fun L => 2 * a - L).sum + b ≤ a)
    (hshape : sortedParts lam =
      rows ++ (List.replicate (a - 1) a ++ if b = 0 then [] else [b])) :
    IsLatin lam := by
  let x (i : ℕ) := rows.getD i 0 - a
  have hx {i : ℕ} (hi : i < rows.length) : 0 < x i ∧ x i < a := by
    have have_width : rows.getD i 0 ∈ rows := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have := hr _ have_width
    dsimp [x]
    omega
  have hs : ∑ i ∈ range rows.length, (a - x i) = (rows.map fun L => 2 * a - L).sum := by
    rw [sum_width_deficits]
    apply Finset.sum_congr rfl
    intro i hi
    have hpos := (hx (Finset.mem_range.mp hi)).1
    dsimp [x] at hpos ⊢
    omega
  have hbudget : b + ∑ j ∈ range rows.length, (a - x j) ≤ a := by
    rwa [hs, Nat.add_comm]
  have hrows (i : ℕ) : rowLen lam i =
      if i < rows.length then a + x i else if i < rows.length + (a - 1) then a else
        if i = rows.length + (a - 1) then b else 0 := by
    unfold rowLen
    rw [hshape]
    exact line_length a b rows (fun L hL => (hr L hL).1) i
  have ht := construct_rows a b rows.length x ha hb (fun _ => hx) hbudget
  dsimp only at ht
  simpa only [IsLatin, hrows] using ht

end NearSquareTableau

/-!
For the multi-repeat branch, it suffices to fill rows shorter than twice the
largest repeated length. The case with just one repeated length a and exactly
a - 1 or a occurrences admits a cyclic construction.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R1

open OMA.S_opg_wide_partition_conjecture

def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    2 ≤ lam.parts.count a → (∀ b > a, lam.parts.count b ≤ 1) →
    (∃ b ≠ a, 2 ≤ lam.parts.count b) → IsWide lam.parts →
    IsLatin (lam.parts.filter (· < 2 * a))

def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    3 ≤ lam.parts.count a → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    lam.parts.count a ≠ a - 1 → lam.parts.count a ≠ a → IsWide lam.parts →
    IsLatin (lam.parts.filter (· < 2 * a))

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H1 := by
  intro multi single n lam hyp hwide
  classical
  let repeated := lam.parts.toFinset.filter (fun a => 2 ≤ lam.parts.count a)
  have valid (v : ℕ) (hv : 2 ≤ lam.parts.count v) : v ∈ repeated :=
    Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hv⟩
  have hn : repeated.Nonempty := by
    rcases hyp with ⟨a, ha⟩ | ⟨a, b, _, ha, _⟩
    · exact ⟨a, valid a (by omega)⟩
    · exact ⟨a, valid a ha⟩
  let a := repeated.max' hn
  have hm : a ∈ repeated := Finset.max'_mem _ _
  have hcount : 2 ≤ lam.parts.count a := (Finset.mem_filter.mp hm).2
  have apos : 0 < a := lam.parts_pos (Multiset.count_pos.mp (by omega))
  have top (b : ℕ) (hb : b > a) : lam.parts.count b ≤ 1 := by
    by_contra! h
    have := Finset.le_max' repeated b (valid b (by omega))
    change b ≤ a at this
    omega
  apply GeneralWideExtension.extend_truncation lam.parts a apos top
  by_cases other : ∃ b ≠ a, 2 ≤ lam.parts.count b
  · exact multi n lam a hcount top other hwide
  have unique (b : ℕ) (hn : b ≠ a) : lam.parts.count b ≤ 1 := by
    by_contra! hh
    exact other ⟨b, hn, by omega⟩
  have hthree : 3 ≤ lam.parts.count a := by
    rcases hyp with ⟨v, hv⟩ | ⟨v, w, hne, hv, hw⟩
    · by_cases hev : v = a
      · simpa only [hev] using hv
      · have := unique v hev
        omega
    · by_cases hev : v = a
      · have := unique w (fun h => hne (hev.trans h.symm))
        omega
      · have := unique v hev
        omega
  let core := lam.parts.filter (· < 2 * a)
  have hc : core.count a = lam.parts.count a :=
    Multiset.count_filter_of_pos (by omega)
  have hw : IsWide core := fun μ hμ => hwide μ (hμ.trans (Multiset.filter_le _ _))
  have hpos (x : ℕ) (hx : x ∈ core) : 0 < x :=
    lam.parts_pos (Multiset.mem_of_mem_filter hx)
  have hlt (x : ℕ) (hx : x ∈ core) : x < 2 * a := (Multiset.mem_filter.mp hx).2
  by_cases hfull : lam.parts.count a = a
  · exact WideNearSquare.square_core core a apos hpos hlt hw (hc.trans hfull)
  by_cases hn : lam.parts.count a = a - 1
  · have hcard : core.count a = a - 1 := hc.trans hn
    have ha : 2 ≤ a := by omega
    have bound := WideNearSquare.capacity core a ha hpos hlt hcard hw
    let big := core.filter (a < ·)
    let short := core.filter (· < a)
    let b := short.sum
    have short_info : b < a ∧ sortedParts short = if b = 0 then [] else [b] := by
      rcases WideNearSquare.classify_short core a hpos bound.1 with h0 | ⟨v, hv, hva, hs⟩
      · change short = 0 at h0
        simp [b, h0, apos, sortedParts]
      · change short = {v} at hs
        simp [b, hs, hv.ne', hva, sortedParts]
    have big_rows (L : ℕ) (hL : L ∈ sortedParts big) : a < L ∧ L < 2*a := by
      have hh : L ∈ big := by simpa [sortedParts] using hL
      exact ⟨(Multiset.mem_filter.mp hh).2, hlt L (Multiset.mem_of_mem_filter hh)⟩
    have shape : sortedParts core =
        sortedParts big ++ (List.replicate (a - 1) a ++ if b = 0 then [] else [b]) := by
      have h := WideNearSquare.sorted_split core a hcard
      change sortedParts core = sortedParts big ++ List.replicate (a-1) a ++ sortedParts short at h
      simpa only [List.append_assoc, short_info.2] using h
    have widths : ((sortedParts big).map fun L => 2*a-L).sum + b ≤ a := by
      have hh := bound.2
      change (big.map fun L => 2 * a - L).sum + b ≤ a at hh
      have hc : (↑(sortedParts big) : Multiset ℕ) = big := Multiset.sort_eq _ _
      rw [← hc] at hh
      simpa using hh
    exact NearSquareTableau.latin_of_layout core a b (sortedParts big)
      ha short_info.1 big_rows widths shape
  · exact single n lam a hthree unique hn hfull hwide

end OMA.R_opg_wide_partition_conjecture_R2_H1_R1
