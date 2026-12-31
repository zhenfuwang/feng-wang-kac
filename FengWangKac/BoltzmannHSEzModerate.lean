import FengWangKac.BoltzmannHSEzLocal

/-! # Critical peak growth on bounded velocity sets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

/-- The coefficient in the relative growth bound is time-integrable
by the center Fisher dissipation estimate. Here the estimate is proved
for individual logarithmic slices, uniformly in their Gaussian constants. -/
theorem moderate_dissipation (h : LocalFisher b γ ν₀)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ + ν₀ = -2) (hR : 0 < R) (K B I : ℝ) :
    ∃ M > (0:ℝ), ∃ P > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → Fisher.information f ≤ I →
      ∀ v, bracket v ≤ R → M ≤ f v → (∀ w, f w ≤ f v) →
      softQ b γ f v ≤ P * (1 + Fisher.Center.diss b γ f) * f v := by
  obtain ⟨M,hM,P,hP,hp⟩ := h.height hb hγ he hR K B I
  obtain ⟨A,hA,ha⟩ := critical_drift hb hγ he B
  refine ⟨M,hM,A*P,mul_pos hA hP,?_⟩
  intro c C a A' L f hf hk hc hi v hv ht hm
  have hD := Fisher.Center.diss_nonneg b γ hf.density
  have hpos := hf.density.pos v
  rcases le_or_gt (softQ b γ f v) 0 with hq|hq
  · exact hq.trans (by positivity)
  refine (ha hf hc v hm).trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hp hf hk hc hi v hv ht hm hq).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hP.le)) hA.le

end FengWangKac.Boltzmann.Continuation.Critical
