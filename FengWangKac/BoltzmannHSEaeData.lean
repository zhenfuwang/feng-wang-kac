import FengWangKac.BoltzmannHSEaeSlice

/-! # Uniform parameters of translated mass bounds along viscosity limits -/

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

open Fisher.LocalCap.Two

theorem power22_estimate (hf : Density f) (h : Expected volume (Relaxation.weight 22 f) K) :
    Expected volume (power22 f) (2^22*K) := by
  refine (h.scale (by positivity)).mono ?_ ?_ ?_
  · exact (Measurable.pow_const (measurable_const.add measurable_norm) _).mul hf.measurable
  · intro v
    exact mul_nonneg (by positivity) (hf.nonneg v)
  intro v
  unfold power22 Relaxation.weight
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [bracket_ge_one v,norm_le_bracket v]) _)
    (hf.nonneg v)

theorem limiting_ball (h : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r) (y : Velocity) :
    (∫ v in closedBall y r, u t v) ≤ ballCost (Fisher.cubicCap f)*r^2 := by
  refine sub_nonpos.mp (ge_of_tendsto' (h.strong t ht) ?_)
  intro n
  rw [velocityL1_comm]
  exact (sub_le_sub_left (ball (S.positive (φ n) ht) (S.cubic _ ht) hr y) _).trans
    (integral_change (h.density _ ht).integrable (S.positive _ ht).integrable _)

theorem spatial_data (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hX : 1 ≤ X) :
    ∃ B ≥ (1:ℝ), ∃ P : ℝ → ℝ, (∀ t, 1 ≤ P t) ∧
      (∀ T, IntegrableOn P (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), Slice (u t) ν₀ X B (P t) := by
  obtain ⟨K,hK,hk⟩ := h.moment 22 (by decide)
  obtain ⟨R,hR,d,hd,hi,he⟩ := h.riesz hb (by linarith)
  let B := max (max ((2+X)^22) (2^22*K)) (ballCost (Fisher.cubicCap f))
  let P := fun t => 1+R*(2+d t)
  have hp (t) : 1 ≤ P t := le_add_of_nonneg_right (mul_nonneg hR.le (by linarith [hd t]))
  have h₁ : (2+X)^22 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B,(one_le_pow₀ (by linarith : 1 ≤ 2+X)).trans h₁,P,hp,?_,?_⟩
  · intro T
    exact (integrableOn_const (by simp)).add
      (((integrableOn_const (by simp)).add hi.integrable.integrableOn).const_mul _)
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t hh ht
  have ht' := (mem_Ioi.mp ht).le
  refine ⟨hb.exponent.1,hu,hX,h₁,hp t,h.density _ ht',
    (power22_estimate (h.density _ ht') (hk _ ht')).trans
      ((le_max_right _ _).trans (le_max_left _ _)),fun y r hr => ?_,fun y => ?_⟩
  · exact (limiting_ball h ht' hr y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hm : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  apply (hh (1+‖y‖) hm y (by linarith)).2.trans
  unfold P
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
