import FengWangKac.BoltzmannHSUzShell

/-! # A local Fisher estimate from a quantitative angular comparison -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

def inflation (K E r γ : ℝ) := (E^γ)⁻¹ + |K| + 1/r^2

theorem inflation_pos (hE : 0 < E) (hr : 0 < r) (K γ : ℝ) :
    0 < inflation K E r γ := by unfold inflation; positivity

theorem collect (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hE : 0 < E)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hL : L ≤ K) (γ ν₀ r : ℝ) :
    δ^ν₀ * (E^γ)⁻¹ * D + (δ^2 * L + M * (L + 1/(δ*r)^2)) ≤
      inflation K E r γ * (δ^ν₀ * D + δ^2 + (δ^2)⁻¹ * M) := by
  let J := inflation K E r γ
  have hJ₁ : (E^γ)⁻¹ ≤ J := by
    unfold J inflation
    linarith only [abs_nonneg K,show 0 ≤ 1/r^2 by positivity]
  have hJ₂ : |K| + 1/r^2 ≤ J := by
    unfold J inflation
    linarith only [show 0 ≤ (E^γ)⁻¹ by positivity]
  have hk : L ≤ |K| := hL.trans (le_abs_self _)
  have hJ₃ : L ≤ J := hk.trans ((le_add_of_nonneg_right (by positivity)).trans hJ₂)
  have h₁ := mul_le_mul_of_nonneg_right hJ₁ (mul_nonneg (Real.rpow_nonneg hδ.1.le ν₀) hD)
  have h₂ := mul_le_mul_of_nonneg_right hJ₃ (sq_nonneg δ)
  have hΔ : 1 ≤ (δ^2)⁻¹ := one_le_inv₀ (pow_pos hδ.1 2) |>.mpr
    (pow_le_one₀ hδ.1.le (hδ.2.trans (by norm_num)))
  have h₃ : L + 1/(δ*r)^2 ≤ J * (δ^2)⁻¹ := by
    rw [one_div] at hJ₂
    rw [mul_pow,one_div,mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hJ₂ (show 0 ≤ (δ^2)⁻¹ by positivity),
      hk,mul_le_mul_of_nonneg_left hΔ (abs_nonneg K)]
  change _ ≤ J * _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hM]

/-- The constants depend only on the angular comparison, the exponent,
the radius for the centers and three macroscopic bounds. -/
theorem CapBound.local_fisher (h : CapBound b ν₀ M) (hM : 0 < M)
    (hγ : VerySoft γ) (hb : b.Folded) (R K B : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {f : Velocity → ℝ} {c C a A L : ℝ} {v₀ : Velocity} {δ : ℝ},
        LogSlice f c C a A L →
        Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun v => f v ^ 3) B →
        information f ≤ K → ‖v₀‖ ≤ R → δ ∈ Ioc (0:ℝ) (1/4) →
        (∫ v in closedBall v₀ δ, f v * ‖logGradient f v‖^2) ≤
          C₀ * (δ^ν₀ * Center.diss b γ f + δ^2 +
            (δ^2)⁻¹*(∫ v in closedBall v₀ (C₁*δ), f v)) := by
  obtain ⟨T,r,E,hp⟩ := parameters R K B
  have hr := hp.aperture.1
  have hE := hp.radius
  have hI := inflation_pos hE hr K γ
  refine ⟨M*inflation K E r γ/(r^2/4),1+E,by positivity,by positivity,?_⟩
  intro f c C a A L v₀ δ hf hk hB hi hv hδ
  have h₁ := hp.pair hf hk hB hv (hδ.2.trans (by norm_num))
  have h₂ := h.integrated hM.le hf hb hγ hr hδ v₀ hE
  rw [overhead_integral hf] at h₂
  have hm : 0 ≤ ∫ v in closedBall v₀ ((1+E)*δ), f v :=
    integral_nonneg (fun _ => (hf.density.pos _).le)
  have h₃ := collect hδ hE hm (Center.diss_nonneg b γ hf.density) hi γ ν₀ r
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (r^2/4),mul_assoc M]
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left h₃ hM.le)

end Fisher.LocalCap
end FengWangKac.Boltzmann
