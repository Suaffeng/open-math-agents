import OMAStatements.S_mo_470654

/-! The Hermitian spectral theorem gives invertibility at a nonreal parameter.
The block determinant and inverse then follow from the Schur complement. -/

open Matrix OMA.S_mo_470654

private theorem isUnit_pencil_of_im_ne_zero {I : Type} [Fintype I] [DecidableEq I]
    {D : Matrix I I ℂ} (hD : D.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (pencil z D) := by
  have hn : z ∉ spectrum ℂ D := by
    intro hm
    rw [hD.spectrum_eq_image_range] at hm
    obtain ⟨r, _, hr⟩ := hm
    exact hz (by simpa using (congrArg Complex.im hr).symm)
  exact spectrum.notMem_iff.mp hn

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  let A := pencil z H
  let B := -E
  let C := -E.conjTranspose
  let K := pencil z D
  let P := Matrix.fromBlocks A B C K
  let S := A - B * K⁻¹ * C
  let M := Matrix.fromBlocks H E E.conjTranspose D
  have hM : M.IsHermitian := hH.fromBlocks rfl hD
  have hPencil : P = pencil z M := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [P, A, B, C, K, M, pencil, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hK : IsUnit K := isUnit_pencil_of_im_ne_zero hD hz
  have hP : IsUnit P := hPencil ▸ isUnit_pencil_of_im_ne_zero hM hz
  letI : Invertible K := hK.invertible
  letI : Invertible P := hP.invertible
  letI : Invertible (A - B * ⅟K * C) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible A B C K
  have hS : IsUnit S := by
    simpa only [S, Matrix.invOf_eq_nonsing_inv] using
      isUnit_of_invertible (A - B * ⅟K * C)
  refine ⟨hK, hS, ?_, ?_⟩
  · simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B C K
  · simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₂₂_eq A B C K
