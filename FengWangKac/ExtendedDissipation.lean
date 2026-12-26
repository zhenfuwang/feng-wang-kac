import FengWangKac.RelativeScoreUnique
import FengWangKac.RareEventExtended

/-!
# Finite domain of the weak relative dissipation

The value is infinite unless a distributional relative score exists
with integrable collision form. On that domain the value agrees with
the dissipation of every weak score. This convention uses a full weak
score, including the components annihilated by the collision form.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N}

def FiniteRelativeDissipation (F : Configuration N → ℝ) (f : Velocity → ℝ) : Prop :=
  ∃ P, HasWeakRelativeScore F f P ∧ Integrable (dissipationDensity F P)

def extendedDissipation (F : Configuration N → ℝ) (f : Velocity → ℝ) : EReal := by
  classical
  exact if h : FiniteRelativeDissipation F f then ↑(dissipation F h.choose) else ⊤

theorem extendedDissipation_of_finite (h : HasWeakRelativeScore F f P)
    (hi : Integrable (dissipationDensity F P)) : extendedDissipation F f = ↑(dissipation F P) := by
  have he : FiniteRelativeDissipation F f := ⟨P,h,hi⟩
  rw [extendedDissipation,dif_pos he,he.choose_spec.1.dissipation_congr h]

theorem extendedDissipation_of_not_finite (h : ¬ FiniteRelativeDissipation F f) :
    extendedDissipation F f = ⊤ := by
  rw [extendedDissipation,dif_neg h]

theorem extendedDissipation_ne_top_iff :
    extendedDissipation F f ≠ ⊤ ↔ FiniteRelativeDissipation F f := by
  constructor
  · intro h
    by_contra he
    exact h (extendedDissipation_of_not_finite he)
  rintro ⟨P,h,hi⟩
  rw [extendedDissipation_of_finite h hi]
  exact EReal.coe_ne_top _

theorem extendedDissipation_ne_bot : extendedDissipation F f ≠ ⊥ := by
  by_cases h : FiniteRelativeDissipation F f
  · obtain ⟨P,h,hi⟩ := h
    rw [extendedDissipation_of_finite h hi]
    exact EReal.coe_ne_bot _
  rw [extendedDissipation_of_not_finite h]
  exact top_ne_bot

/-- For upper estimates, charge infinite cost outside the domain of
absolute integrability. This avoids taking an undefined signed integral. -/
def extendedDefect (f : Velocity → ℝ) (F : Configuration N → ℝ) : EReal := by
  classical
  exact if Integrable (fun V => meanFieldDefect f V * F V) then ↑(integratedDefect f F) else ⊤

theorem extendedDefect_of_integrable (h : Integrable (fun V => meanFieldDefect f V * F V)) :
    extendedDefect f F = ↑(integratedDefect f F) := by
  rw [extendedDefect,if_pos h]

end FengWangKac
