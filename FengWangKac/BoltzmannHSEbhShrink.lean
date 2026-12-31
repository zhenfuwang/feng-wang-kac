import FengWangKac.BoltzmannHSEbhPrice

/-! # Relative smallness of the dilation and source in the forward step -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

variable (H₀ : Setup u ν₀ (X+1) T)

theorem echo_small (hα : α < 3) :
    ∀ᶠ K in atTop, 8*H₀.echo K*(16*K)^α ≤ H₀.drag K/4 := by
  filter_upwards [large_cost (sub_pos.mpr hα) (by norm_num : 0 < (1:ℝ)/4)
    (8*H₀.quotient*16^α),eventually_ge_atTop (1:ℝ)] with K he hK
  have hp := H₀.drag_pos hK
  have hk : 0 < K := by positivity
  have hh := H₀.echo_eq hK 8 ((16*K)^α)
  rw [neg_sub,Real.rpow_sub hk,show K^(3:ℝ) = K^3 by norm_num] at he
  rw [show H₀.drag K / 4 = 1/4 * H₀.drag K by ring,
    ← div_le_iff₀ hp,mul_comm (8:ℝ),hh,Real.mul_rpow (by positivity) hk.le]
  exact (le_of_eq (by ring)).trans he

theorem arithmetic (hr : 0 < r) (hM : 0 < M) (hK : 1 ≤ K)
    (he : 8*H₀.echo K*(16*K)^α ≤ H₀.drag K/4)
    (hp : P ≤ H₀.drag K/(8*2^α))
    (hs : C*r^(3+ν₀) ≤ (H₀.drag K*M/4)*r^α) :
    P*(2*(M*(2*r)^α)) + C*r^(3+ν₀) +
      4*H₀.echo K * (2*(M*(2*(8*K*r))^α)) ≤ H₀.drag K * (3*M*r^α/4) := by
  have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ M*r^α by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hp)
    (show 0 ≤ M*r^α by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
    show 2*(8*K*r) = 16*K*r by ring,Real.mul_rpow (by positivity : 0 ≤ 16*K) hr.le]
  linarith only [hs,h₁,h₂]

theorem thresholds (h : Powers ν₀ α δ) (hM : 0 < M) (C : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ A L, Separation K A L r ∧
      localPrice H₀.B C H₀.G (α-δ*3) ν₀ L A r * (2*(M*(2*r)^α)) +
        localSource H₀.B C H₀.G (α-δ*3) ν₀ * r^(3+ν₀) +
        4*H₀.echo K * (2*(M*(2*(8*K*r))^α)) ≤ H₀.drag K * (3*M*r^α/4) := by
  obtain ⟨K,he,hK⟩ := ((echo_small H₀ h.upper).and (eventually_ge_atTop 1)).exists
  have hd := H₀.drag_pos hK
  obtain ⟨A,L,hh⟩ := price_small h hK (by positivity : 0 < H₀.drag K/(8*2^α)) H₀.B C H₀.G
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,source_small h (by positivity : 0 < H₀.drag K*M/4)
    (localSource H₀.B C H₀.G (α-δ*3) ν₀)] with r hp hs
  exact ⟨A,L,hp.1,arithmetic H₀ hp.1.positive hM hK he hp.2 hs⟩

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
