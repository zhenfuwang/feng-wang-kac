import FengWangKac.BoltzmannHSEmAbsorb

/-! # Center dissipation and damping at polynomially expanding critical peak locations -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem moderate_peak (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : γ + ν₀ = -2) (K B : ℝ) :
    ∃ α > (0:ℝ), ∃ M > (0:ℝ), ∃ P > (0:ℝ),
      ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
        LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
        ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → bracket v ≤ (f v)^α →
        softQ b γ f v ≤ (P * Fisher.Center.diss b γ f - 1) * (f v)^(1+3*ν₀/4) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Moderate.damping hb hγ he K B)
  obtain ⟨P,hP,hp⟩ := critical_drift hb hγ he B
  refine ⟨_, Moderate.power_pos hγ hb.exponent.1, max 1 M,
    zero_lt_one.trans_le (le_max_left _ _), P+1, by positivity, ?_⟩
  intro c C a A L f hf hk hB hi v hm ht hv
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have hx := hf.density.pos v
  have hd := Fisher.Center.diss_nonneg b γ hf.density
  rcases le_total (Fisher.Center.diss b γ f) ((f v)^(ν₀/4)) with h|h
  · have hh := hM (f v) h₂ hf hk hB hi h v hm rfl hv
    have h₀ := mul_nonneg (mul_nonneg (add_pos hP zero_lt_one).le hd)
      (show 0 ≤ (f v)^(1+3*ν₀/4) by positivity)
    linarith only [hh,h₀]
  have h₃ : 1 ≤ (f v)^(ν₀/4) := Real.one_le_rpow h₁ (by linarith [hb.exponent.1])
  have h₄ : P * (f v)^(ν₀/4) ≤ (P+1)*Fisher.Center.diss b γ f -1 :=
    by linarith only [h₃,h,mul_le_mul_of_nonneg_left h hP.le]
  refine (hp hf hB v hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₄ (by positivity)))
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hx,
    show ν₀/4+(1+3*ν₀/4) = ν₀ + 1 by ring, Real.rpow_add hx, Real.rpow_one]

end FengWangKac.Boltzmann.Continuation.Critical
