import OMAStatements.S_mo_468958
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Rishabh Kothary's characteristic-two example. Each of the two evaluations
factors the injective fourth-power expansion. The third evaluation kills the
nonzero relation X₁ − X₀². -/

open MvPolynomial OMA.S_mo_468958

private abbrev Poly := MvPolynomial (Fin 2) (ZMod 2)

private theorem independent_of_comp_expand (v : Fin 2 → Poly) (T : Poly →ₐ[ZMod 2] Poly)
    (h₀ : T (v 0) = X 0 ^ 4) (h₁ : T (v 1) = X 1 ^ 4) :
    AlgebraicIndependent (ZMod 2) v := by
  have heq : T.comp (aeval v) = expand 4 := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, expand_X]
    fin_cases i
    · exact h₀
    · exact h₁
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply MvPolynomial.expand_injective (by decide : 0 < 4)
  simpa only [← heq, AlgHom.comp_apply] using congrArg T hpq

theorem OMA.solution : type_of% @OMA.S_mo_468958.main := by
  letI : CharP Poly 2 := charP_of_injective_ringHom
    (f := (C : ZMod 2 →+* Poly)) (C_injective (Fin 2) (ZMod 2)) 2
  refine ⟨?_, ?_, ?_⟩
  · let T : Poly →ₐ[ZMod 2] Poly := aeval ![X 1 ^ 2, X 1 + X 0 ^ 2]
    apply independent_of_comp_expand _ T
    · change T f1 = X 0 ^ 4
      calc
        T f1 = X 1 ^ 2 + (X 1 + X 0 ^ 2) ^ 2 := by simp [T, f1]
        _ = X 0 ^ 4 := by
          rw [CharTwo.add_sq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ← pow_mul]
    · change T g = X 1 ^ 4
      simp [T, g, ← pow_mul]
  · let T : Poly →ₐ[ZMod 2] Poly := aeval ![X 0 ^ 4 + X 1 ^ 2, X 1]
    apply independent_of_comp_expand _ T
    · change T f1 = X 0 ^ 4
      calc
        T f1 = X 0 ^ 4 + X 1 ^ 2 + X 1 ^ 2 := by simp [T, f1]
        _ = X 0 ^ 4 := CharTwo.add_cancel_right _ _
    · change T h = X 1 ^ 4
      simp [T, h]
  · intro hind
    let p : Poly := X 1 - X 0 ^ 2
    have hp : p ≠ 0 := by
      intro hp0
      have hh := congrArg (MvPolynomial.eval ![(0 : ZMod 2), 1]) hp0
      simpa [p] using hh
    apply hp
    apply hind.eq_zero_of_aeval_eq_zero
    calc
      aeval ![f1, f2] p = f2 - f1 ^ 2 := by simp [p]
      _ = 0 := by
        rw [f2, f1, g, h, CharTwo.add_sq, ← pow_mul, sub_self]
