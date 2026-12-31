import FengWangKac.BoltzmannHSEyAnnulus

/-! # A radius with small scale-normalized mass, uniformly over cubic balls -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

/-- Given any starting scale `K/M`, some bounded multiple has small
normalized mass, with no compactness assumption on the family of densities. -/
theorem good_radius (hε : 0 < ε) (hL : 0 < L) (hK : 0 < K) (B : ℝ) :
    ∃ K' ≥ K, ∀ ⦃f : Velocity → ℝ⦄, PositiveDensity f →
      Expected volume (fun w => f w^3) B → ∀ (v : Velocity) (M : ℝ), 0 < M →
        ∃ r ∈ Icc (K/M) (K'/M), (∫ w in closedBall v (L*r), f w) ≤ ε * r^2 := by
  obtain ⟨q,hq,κ,hκ,δ,hδ,h₁,h₂,h₃⟩ := scale_parameters hε hL B
  obtain ⟨N,hN⟩ := exists_nat_gt (B/δ)
  have hq' := zero_lt_one.trans_le hq
  refine ⟨q^N*K,le_mul_of_one_le_left hK.le (one_le_pow₀ hq),?_⟩
  intro f hf hB v M hM
  by_contra! h
  let R (j : ℕ) := q^j * K / M
  have hp (j : ℕ) : 0 < R j := by unfold R; positivity
  have hr (j : ℕ) (hj : j ≤ N) : R j ∈ Icc (K/M) (q^N*K/M) := by
    refine ⟨div_le_div_of_nonneg_right (le_mul_of_one_le_left hK.le (one_le_pow₀ hq))
      hM.le,div_le_div_of_nonneg_right ?_ hM.le⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hj) hK.le

  have hh (j : ℕ) (hj : j ≤ N) :
      j * δ ≤ ∫ w in closedBall v (L*R j), f w^3 := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact setIntegral_nonneg measurableSet_closedBall fun _ _ => (pow_pos (hf.pos _) 3).le
    | succ j ih =>
      have he : R (j+1) = q * R j := by
        unfold R
        rw [pow_succ]
        ring
      have ho := h (R (j+1)) (hr _ hj)
      rw [he] at ho
      rw [Nat.cast_succ,add_mul,one_mul,he]
      exact (add_le_add (ih (by omega)) le_rfl).trans
        (annulus_growth hf hB hL hq hκ h₁ h₂ h₃ (hp j) ho)
  have hU := (hh N le_rfl).trans ((setIntegral_le_integral hB.integrable
    (ae_of_all _ fun w => (pow_pos (hf.pos w) 3).le)).trans hB.le)
  exact ((div_lt_iff₀ hδ).mp hN).not_ge hU

end FengWangKac.Boltzmann.Continuation.Critical
