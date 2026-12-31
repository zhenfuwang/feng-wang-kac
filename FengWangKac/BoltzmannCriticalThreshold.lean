import FengWangKac.BoltzmannCriticalRadius

/-! # Absorption at equal scaling exponents by making the tail small -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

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
namespace Critical

theorem choose_radius (hγ : VerySoft γ) (hc : 0 < c) (B K : ℝ) :
    ∃ d > 0, 4*B*(d^(3+γ)*(K+1)) ≤ c/2 := by
  have he : 0 < 3 + γ := by linarith [hγ.1]
  have ht := (((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).continuousWithinAt
    (s := Ioi (0:ℝ))).tendsto.mul_const (K+1)).const_mul (4*B)
  simp only [Real.zero_rpow he.ne',zero_mul,mul_zero] at ht
  exact (eventually_mem_nhdsWithin.and (ht.eventually (ge_mem_nhds (half_pos hc)))).exists

theorem choose_peak (hc : 0 < c) (hρ : 0 < ρ) (hν : 0 < ν₀) (U B K L : ℝ)
    (hd : 4*B*K ≤ c/2) :
    ∃ m > 0, ∀ M ≥ m, 2*(U/M^(ρ/3)) ≤ π/2 ∧
      4*B*(L + K * (M^(ρ/3))^ν₀) ≤ c * (M^(ρ/3))^ν₀ := by
  have hi := tendsto_rpow_atTop (by positivity : 0 < ρ/3)
  have hh := ((tendsto_rpow_atTop hν).comp hi).const_mul_atTop (half_pos hc)
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    ((hi.eventually (eventually_ge_atTop (4*U/π))).and
      (hh.eventually (eventually_ge_atTop (4*B*L)))))
  refine ⟨m,(hm m le_rfl).1,?_⟩
  intro M hM
  obtain ⟨hp,ha,hb⟩ := hm M hM
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ pi_pos).mp ha]
  change 4*B*L ≤ c/2 * (M^(ρ/3))^ν₀ at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (M^(ρ/3))^ν₀)]

theorem absorb (hM : 0 < M) (hX : 0 < X) (hd : 0 ≤ d)
    (ha : 4*d*K ≤ c*r*Y) (hb : y₁ ≤ 1 + K/X)
    (he : 2*y₀ ≤ 4*(M*y₁)*d - (c*Y)*(r*M/X)) : y₀ ≤ (2*d)*M := by
  have hi := mul_le_mul_of_nonneg_right ha (div_nonneg hM.le hX.le)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*M*d by positivity)
  simp only [div_eq_mul_inv] at hi hh he
  linarith only [hi,hh,he]

end Critical
end Continuation
end FengWangKac.Boltzmann
