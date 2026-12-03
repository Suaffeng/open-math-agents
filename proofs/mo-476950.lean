import OMAStatements.S_mo_476950

/-! The two commuting idempotents give a projection onto their common fixed points. -/

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  let p := f.comp g
  have hf' (x : X) : f (f x) = f x :=
    congrArg (fun h : sSupHom X X => h x) hf
  have hg' (x : X) : g (g x) = g x :=
    congrArg (fun h : sSupHom X X => h x) hg
  have hfg' (x : X) : f (g x) = g (f x) :=
    congrArg (fun h : sSupHom X X => h x) hfg
  have hpf (x : X) : p (f x) = p x := by
    change f (g (f x)) = f (g x)
    rw [← hfg' x, hf' (g x)]
  have hpg (x : X) : p (g x) = p x := by
    change f (g (g x)) = f (g x)
    rw [hg' x]
  refine ⟨sSupHom.ext fun x => (hpf (g x)).trans (hpg x), ?_,
    sSupHom.ext hpf, sSupHom.ext hpg, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨hf' (g y), (hfg' (g y)).symm.trans (congrArg (fun z => f z) (hg' y))⟩
    · rintro ⟨hfx, hgx⟩
      refine ⟨x, ?_⟩
      change f (g x) = x
      rw [hgx, hfx]
  · intro Y _ q
    constructor
    · rintro ⟨hqf, hqg⟩
      apply sSupHom.ext
      intro x
      have ha := congrArg (fun h : sSupHom X Y => h (g x)) hqf
      have hb := congrArg (fun h : sSupHom X Y => h x) hqg
      exact ha.trans hb
    · intro hqp
      have hq (x : X) : q (p x) = q x :=
        congrArg (fun h : sSupHom X Y => h x) hqp
      exact ⟨sSupHom.ext fun x => (hq (f x)).symm.trans
          ((congrArg (fun z => q z) (hpf x)).trans (hq x)),
        sSupHom.ext fun x => (hq (g x)).symm.trans
          ((congrArg (fun z => q z) (hpg x)).trans (hq x))⟩
