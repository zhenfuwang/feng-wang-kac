import FengWangKac.BoltzmannHSEbgPowers

/-! # Uniformly small interaction prices on all sufficiently short scales -/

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

theorem far_small (hv : 0 < ν₀) (hK : 1 ≤ K) (hε : 0 < ε) (B C G : ℝ) :
    ∃ A L : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), Separation K A L r ∧
      farCost ν₀ B G L A r * C ≤ ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨A,h₁,hA⟩ := ((large_cost hv hδ (wideCost G*B*C)).and
    (eventually_ge_atTop (4*K))).exists
  obtain ⟨L,h₂,hL⟩ := ((large_cost zero_lt_one hδ (freezingCost A G*B*C)).and
    (eventually_ge_atTop (16*A))).exists
  rw [Real.rpow_neg (by linarith : 0 ≤ L),Real.rpow_one,← div_eq_mul_inv] at h₂
  refine ⟨A,L,?_⟩
  filter_upwards [eventually_separated hK hA hL,
    small_cost (by norm_num : 0 < (1:ℝ)/2) hδ (taperCost A G*B*C)] with r hs h₃
  rw [← Real.sqrt_eq_rpow] at h₃
  refine ⟨hs,?_⟩
  unfold farCost minorCost
  exact le_trans (le_of_eq (by ring)) ((add_le_add (add_le_add h₂ h₃) h₁).trans
    (show ε/3+ε/3+ε/3 ≤ ε by linarith))

theorem price_small (h : Powers ν₀ α δ) (hK : 1 ≤ K) (hε : 0 < ε) (B C G : ℝ) :
    ∃ A L : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), Separation K A L r ∧
      localPrice B C G (α-δ*3) ν₀ L A r ≤ ε := by
  obtain ⟨A,L,he⟩ := far_small h.positive hK (half_pos hε) B
    (allowance B C (α-δ*3) ν₀) G
  refine ⟨A,L,?_⟩
  filter_upwards [he,near_small h.weight h.inside B C G L _ (half_pos hε)] with r hs hn
  rw [Real.rpow_zero,mul_one] at hn
  exact ⟨hs.1,(add_le_add hn hs.2).trans_eq (add_halves ε)⟩

theorem source_small (h : Powers ν₀ α δ) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C*r^(3+ν₀) ≤ ε*r^α :=
  ((Power.const C).mul (Power.base (3+ν₀))).small
    (by linarith [h.positive,h.upper] : α < 0+(3+ν₀)) ε hε

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
