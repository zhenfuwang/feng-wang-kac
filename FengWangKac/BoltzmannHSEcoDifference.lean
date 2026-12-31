import FengWangKac.BoltzmannHSEcoWeight

/-! # Uniform second differences of rescaled polynomial weights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
theorem powers (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ t a b : ℝ, 0 ≤ t → t ≤ 8 →
      |a-1| ≤ 10*t → |b-1| ≤ 10*t → a+b-2 ≤ 2*t^2 →
      |a^n-1| ≤ C*t ∧ |b^n-1| ≤ C*t ∧ a^n+b^n-2 ≤ C*t^2 := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun t a b ht _ _ _ _ => ?_⟩
    simp [ht]
    nlinarith
  | succ n ih =>
    obtain ⟨C,hc,h⟩ := ih
    refine ⟨100*C+10,by linarith,?_⟩
    intro t a b ht ht' ha hb hd
    obtain ⟨h1,h2,h3⟩ := h t a b ht ht' ha hb hd
    have first (z : ℝ) (hz : |z-1| ≤ 10*t) (h' : |z^n-1| ≤ C*t) :
        |z^(n+1)-1| ≤ (100*C+10)*t := by
      have h₀ : |z| ≤ 81 := by
        have hi := abs_add_le (z-1) 1
        rw [sub_add_cancel,abs_one] at hi
        linarith
      rw [pow_succ,show z^n*z-1 = (z^n-1)*z+(z-1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact (add_le_add (mul_le_mul h' h₀ (abs_nonneg _) (by positivity)) hz).trans
        (by nlinarith)
    refine ⟨first a ha h1,first b hb h2,?_⟩
    have h₄ := (le_abs_self _).trans ((abs_mul (a^n-1) (a-1)).trans_le
      (mul_le_mul h1 ha (abs_nonneg _) (by positivity)))
    have h₅ := (le_abs_self _).trans ((abs_mul (b^n-1) (b-1)).trans_le
      (mul_le_mul h2 hb (abs_nonneg _) (by positivity)))
    rw [pow_succ,pow_succ]
    linarith only [h₄,h₅,h3,hd,sq_nonneg t,
      mul_nonneg (show 0 ≤ C by linarith) (sq_nonneg t)]

theorem linear (hr : 0 < r) (hh : ‖h‖ ≤ 8*r) (x : Velocity) :
    |square r (x+h)/square r x-1| ≤ 10*(‖h‖/r) := by
  have hx := square_pos hr x
  rw [div_sub_one hx.ne',abs_div,abs_of_pos hx]
  have hi := abs_le.mp (abs_real_inner_le_norm x h)
  have he : r*‖x‖*‖h‖ ≤ square r x*‖h‖ :=
    mul_le_mul_of_nonneg_right (by unfold square; nlinarith [sq_nonneg (r-‖x‖)])
      (norm_nonneg _)
  have hp := mul_le_mul_of_nonneg_right (show r^2 ≤ square r x from
    le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg h)
  rw [div_le_iff₀ hx,abs_le]
  unfold square at *
  rw [norm_add_sq_real]
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_right hi.1 hr.le,
    mul_le_mul_of_nonneg_right hi.2 hr.le,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ r*‖h‖ by positivity)]

theorem doubled (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ r > (0:ℝ), ∀ h : Velocity, ‖h‖ ≤ 8*r → ∀ x : Velocity,
      (square r (x-h)/square r x)^n + (square r (x+h)/square r x)^n - 2 ≤ C*(‖h‖/r)^2 := by
  obtain ⟨C,hc,h⟩ := powers n
  refine ⟨C,hc,?_⟩
  intro r hr z hz x
  have h₁ := linear hr hz x
  have h₂ := linear (h := -z) hr (by simpa using hz) x
  rw [norm_neg,← sub_eq_add_neg] at h₂
  refine (h _ _ _ (by positivity) ((div_le_iff₀ hr).mpr hz) h₂ h₁ ?_).2.2
  have hx := square_pos hr x
  field_simp
  unfold square
  rw [norm_add_sq_real,norm_sub_sq_real]
  nlinarith [sq_nonneg (‖x‖*‖z‖)]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
