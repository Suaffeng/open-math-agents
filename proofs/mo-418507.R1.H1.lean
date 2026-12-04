import OMAReductions.R_mo_418507_R1

/-! A reversible transfer between the two columns of a binary matrix. -/
-- Credit: @Suaffeng

namespace TwoColumnTransfer

open Finset OMA.S_mo_418507

private def pack {k : ℕ} (u v : Finset (Fin k)) : Finset (Fin k × Fin 2) :=
  u ×ˢ {0} ∪ v ×ˢ {1}

private def leftCol {k : ℕ} (M : Finset (Fin k × Fin 2)) : Finset (Fin k) :=
  univ.filter (fun r => (r,0) ∈ M)

private lemma card_pack {k : ℕ} (u v : Finset (Fin k)) : (pack u v).card = u.card + v.card := by
  have hd : Disjoint (u ×ˢ ({0} : Finset (Fin 2))) (v ×ˢ ({1} : Finset (Fin 2))) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ h₁ h₂
    fin_cases b <;> simp_all
  rw [pack, card_union_of_disjoint hd,card_product,card_product]
  simp

private lemma left_pack {k : ℕ} (u v : Finset (Fin k)) : leftCol (pack u v) = u := by
  ext r
  simp [leftCol,pack]

private lemma pack_mem {k i : ℕ} {u v : Finset (Fin k)} (hc : u.card + v.card = i)
    (hu : Even u.card) (hv : Even v.card) : pack u v ∈ B k 2 i := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, (card_pack u v).trans hc⟩, ?_⟩
  intro c
  fin_cases c
  · have eq : ((pack u v).filter (fun p => p.2 = 0)) = u ×ˢ {0} := by
      ext ⟨a,b⟩
      fin_cases b <;> simp [pack]
    simpa [eq] using hu
  · have eq : ((pack u v).filter (fun p => p.2 = 1)) = v ×ˢ {1} := by
      ext ⟨a,b⟩
      fin_cases b <;> simp [pack]
    simpa [eq] using hv

private lemma unpack {k i : ℕ} (M : Finset (Fin k × Fin 2)) (hM : M ∈ A k 2 i) :
    M = pack (leftCol M) (leftCol M) := by
  have he := (mem_filter.mp hM).2
  have both (r : Fin k) : (r,0) ∈ M ↔ (r,1) ∈ M := by
    have hr := he r
    by_contra hn
    have cases : ((r,0) ∈ M ∧ (r,1) ∉ M) ∨ ((r,1) ∈ M ∧ (r,0) ∉ M) := by tauto
    rcases cases with h | h
    · have eq : (M.filter (fun p => p.1 = r)) = {(r,0)} := by
        ext ⟨u,c⟩
        fin_cases c <;> simp <;> grind
      simp [eq] at hr
    · have eq : (M.filter (fun p => p.1 = r)) = {(r,1)} := by
        ext ⟨u,c⟩
        fin_cases c <;> simp <;> grind
      simp [eq] at hr
  ext ⟨r,c⟩
  fin_cases c <;> simp [pack,leftCol,both]

private def flip {k : ℕ} (r : Fin k) (s : Finset (Fin k)) : Finset (Fin k) :=
  if r ∈ s then s.erase r else insert r s

private lemma flip_twice {k : ℕ} (r : Fin k) (s : Finset (Fin k)) : flip r (flip r s) = s := by
  by_cases h : r ∈ s <;> simp [flip,h]

private lemma encode {k i : ℕ} (r : Fin k) (hi : i + 1 ≤ k) (s : Finset (Fin k))
    (hs : s.card + s.card = i) : ∃ T ∈ B k 2 i,
    leftCol T = if Even (i / 2) then s else flip r s := by
  have hi2 : i / 2 = s.card := by omega
  rw [hi2]
  by_cases ev : Even s.card
  · exact ⟨pack s s,pack_mem hs ev ev,by simp [ev,left_pack]⟩
  have odd : Odd s.card := Nat.not_even_iff_odd.mp ev
  have hpos : 0 < s.card := by obtain ⟨z,hz⟩ := odd; omega
  by_cases hr : r ∈ s
  · have hc : s.card < (univ : Finset (Fin k)).card := by simpa only [card_univ,Fintype.card_fin] using (show s.card < k by omega)
    obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨pack (s.erase r) (insert t s), pack_mem ?_ ?_ ?_, by simp [ev,flip,hr,left_pack]⟩
    · rw [card_erase_of_mem hr, card_insert_of_notMem ht]; omega
    · rw [card_erase_of_mem hr]; obtain ⟨z,hz⟩ := odd; exact ⟨z,by omega⟩
    · rw [card_insert_of_notMem ht]; obtain ⟨z,hz⟩ := odd; exact ⟨z+1,by omega⟩
  · obtain ⟨t,ht⟩ := card_pos.mp hpos
    refine ⟨pack (insert r s) (s.erase t), pack_mem ?_ ?_ ?_, by simp [ev,flip,hr,left_pack]⟩
    · rw [card_insert_of_notMem hr,card_erase_of_mem ht]; omega
    · rw [card_insert_of_notMem hr]; obtain ⟨z,hz⟩ := odd; exact ⟨z+1,by omega⟩
    · rw [card_erase_of_mem ht]; obtain ⟨z,hz⟩ := odd; exact ⟨z,by omega⟩

end TwoColumnTransfer

open Finset OMA.S_mo_418507 TwoColumnTransfer in
theorem OMA.solution : OMA.R_mo_418507_R1.H1 := by
  classical
  intro k i hk _ hi
  let r : Fin k := ⟨0,by omega⟩
  have make (M : {M // M ∈ A k 2 i}) : ∃ T ∈ B k 2 i,
      leftCol T = if Even (i/2) then leftCol M.val else flip r (leftCol M.val) := by
    apply encode r hi
    rw [← card_pack, ← unpack M.val M.property]
    exact (mem_powersetCard.mp (mem_filter.mp M.property).1).2
  choose T hB hL using make
  let f (M : {M // M ∈ A k 2 i}) : {T // T ∈ B k 2 i} := ⟨T M, hB M⟩
  have inject : Function.Injective f := by
    intro M N eq
    have h := congrArg (fun z : {T // T ∈ B k 2 i} => leftCol z.val) eq
    change leftCol (T M) = leftCol (T N) at h
    rw [hL M, hL N] at h
    have equal : leftCol M.val = leftCol N.val := by
      by_cases ev : Even (i/2)
      · simpa [ev] using h
      · simp only [if_neg ev] at h
        simpa only [flip_twice] using congrArg (flip r) h
    apply Subtype.ext
    rw [unpack M.val M.property,unpack N.val N.property,equal]
  simpa using Fintype.card_le_of_injective f inject
