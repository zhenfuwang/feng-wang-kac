import FengWangKac.BoltzmannHSEyLoss

/-! # Small relative loss when the local cubic mass is small -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem choose_scales (hγ : VerySoft γ) (hν : 0 < ν₀)
    (hε : 0 < ε) (H B : ℝ) :
    ∃ d > (0:ℝ), ∃ R > (0:ℝ),
      d^(3+γ)*H + d^γ * d^3 + (H+B)/R^ν₀ ≤ ε := by
  obtain ⟨d,hd,hc⟩ := choose_radius hγ hε (1/4) H
  have he := (tendsto_rpow_atTop hν).const_mul_atTop (half_pos hε)
  obtain ⟨R,hR,h₁⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (he.eventually (eventually_ge_atTop (H+B)))).exists
  have h₂ : (H+B)/R^ν₀ ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr h₁
  have h₃ : d^γ * d^3 = d^(3+γ) := by
    rw [Real.rpow_add hd,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,mul_comm]
  refine ⟨d,hd,R,hR,?_⟩
  rw [h₃]
  linarith only [hc,h₂]

theorem loss_if_small (hγ : VerySoft γ) (hν : 0 < ν₀) (he : γ + ν₀ = -2)
    (hε : 0 < ε) (B : ℝ) :
    ∃ δ > (0:ℝ), ∃ R > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄, PositiveDensity f → Continuous f →
      Expected volume (fun w => f w^3) B → ∀ (v : Velocity) (M : ℝ), (∀ w, f w ≤ M) →
      (∫ w in closedBall v (R/M), f w^3) ≤ δ → Continuation.loss γ f v ≤ M^ν₀ * ε := by
  have h : Balance γ ν₀ 3 := ⟨hγ,hν,by norm_num,by linarith only [he]⟩
  obtain ⟨d,hd,R,hR,hc⟩ := choose_scales hγ hν hε (∫ z, kernel γ 3 z) B
  refine ⟨d^3,by positivity,R,hR,?_⟩
  intro f hf hf' hB v M hm hs
  have hM := (hf.pos v).trans_le (hm _)
  have hl := loss_split h (div_pos hd hM) (div_pos hR hM) hf hf' hm hB v
  rw [scale_inner he hd hM,scale_outer he hR hM,← mul_add] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hc) (by positivity))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))) le_rfl

end FengWangKac.Boltzmann.Continuation.Critical
