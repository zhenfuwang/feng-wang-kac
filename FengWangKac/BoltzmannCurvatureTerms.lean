import FengWangKac.BoltzmannCurvatureProjection

/-! # Comparison of the angular density contrast and the projected score -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

open Fisher (Directions angular contrast mismatch iterated)

theorem mismatch_le (hX : 0 < X) (hY : 0 < Y) :
    mismatch (X^2) (Y^2) ≤ 2*(Y-X)^2 := by
  rw [mismatch,div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg (sq_nonneg (Y-X)) 2]

theorem contrast_bound (g : Velocity → ℝ) (e d : Direction) :
    contrast g (e,d) ≤ 2*jump g e d := by
  unfold contrast jump
  rw [← root_sq,← root_sq]
  exact mismatch_le (exp_pos _) (exp_pos _)

theorem projected_le (g : Velocity → ℝ) (e d : Direction) :
    projected g e d ≤ exp (g e) * ‖Fisher.angular g e - Fisher.angular g d‖^2 := by
  have hi := abs_real_inner_le_norm (Fisher.angular g e - Fisher.angular g d) (d : Velocity)
  rw [unit_norm,mul_one,inner_sub_left,Fisher.angular,Fisher.angular,ortho_left,sub_zero] at hi
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hi.trans (le_abs_self _))) (exp_pos _).le

theorem iterated_bound (g : Velocity → ℝ) (e d : Direction) :
    projected g e d + projected g d e ≤ 4*iterated g (e,d) := by
  have hd := projected_le g d e
  rw [norm_sub_rev] at hd
  unfold iterated
  exact (add_le_add (projected_le g e d) hd).trans_eq (by ring)

theorem projected_cont (hg : ContDiff ℝ 2 g) :
    Continuous (fun p : Directions => projected g p.1 p.2) :=
  (hg.continuous.comp (continuous_subtype_val.comp continuous_fst)).rexp.mul
    (((Fisher.angular_continuous hg).comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtype_val.comp continuous_snd) |>.pow 2)

theorem contrast_cont (hg : ContDiff ℝ 2 g) : Continuous (contrast g) := by
  have hi := hg.continuous
  unfold contrast mismatch
  apply Continuous.div <;> first | fun_prop | intro p; positivity

theorem iterated_cont (hg : ContDiff ℝ 2 g) : Continuous (iterated g) := by
  have hi := hg.continuous
  have ha := Fisher.angular_continuous hg
  unfold iterated
  fun_prop

end Curvature

end FengWangKac.Boltzmann
