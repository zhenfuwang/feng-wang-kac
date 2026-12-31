import FengWangKac.BoltzmannCapMassWait

/-! # A finite time budget for iteration through infinitely many scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

def start (T δ a ν₀ ρ : ℝ) := T-δ*a^ν₀*(1+ρ^ν₀)/2

theorem start_bounds (hδ : 0 < δ) (ha : 0 < a) (hν : 0 < ν₀) (T : ℝ)
    (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    T-δ*a^ν₀ ≤ start T δ a ν₀ ρ ∧ start T δ a ν₀ ρ ≤ T-δ*a^ν₀/2 := by
  have ht : 0 ≤ δ*a^ν₀ := by positivity
  have hh := Real.rpow_le_one hρ.1.le hρ.2 hν.le
  unfold start
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh ht]
  · linarith only [mul_nonneg ht (Real.rpow_nonneg hρ.1.le ν₀)]

variable {π₁ : Powers κ ν₀ j}

def Ready (π₁ : Powers κ ν₀ j) (N C P c δ ρ : ℝ) : Prop :=
  Placement ρ (ρ^π₁.q) (ρ^(-π₁.k)) (ρ^(-π₁.w)) (ρ^(-π₁.ℓ)) (ρ^(-π₁.η)) ∧
  loadAt π₁ N C P ρ ≤ c/2*ρ^π₁.d ∧
  ρ^ν₀ ≤ 1/2*ρ^(π₁.q*ν₀) ∧
  exp (-(c*δ/8*ρ^(-(ν₀-π₁.q*ν₀-π₁.d)))) ≤ ρ^j

theorem Powers.ready (π₁ : Powers κ ν₀ j) (N C P : ℝ)
    (hν : 0 < ν₀) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ready π₁ N C P c δ ρ := by
  exact π₁.placement.and (((π₁.small_errors N C (total P j κ)) _ (half_pos hc)).and
    (((Power.base ν₀).small (mul_lt_of_lt_one_left hν π₁.radius.2) _ (by norm_num :
      (0:ℝ) < 1/2)).and ((exponential_small (sub_pos.mpr π₁.wait)
        (by positivity : 0 < c*δ/8) j).unit)))

theorem Ready.attenuation (h : Ready π₁ N C P c δ ρ)
    (hc : 0 < c) (ha : 0 < a) (hδ : 0 < δ) (ht : start T δ a ν₀ ρ ≤ t) :
    exp (-(factor π₁ a c ρ*(t-start T δ a ν₀ (ρ^π₁.q)))) ≤ ρ^j := by
  have hρ := h.1.small.1
  have he : δ*a^ν₀/4 * ρ^(π₁.q*ν₀) ≤ t-start T δ a ν₀ (ρ^π₁.q) := by
    unfold start at ht ⊢
    rw [← Real.rpow_mul hρ.le]
    linarith only [ht,mul_le_mul_of_nonneg_left h.2.2.1 (show 0 ≤ δ*a^ν₀ by positivity)]
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h.2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (π₁.factor_pos ha hc hρ).le)
  rw [show -(ν₀-π₁.q*ν₀-π₁.d) = π₁.d + π₁.q*ν₀-ν₀ by ring,
    Real.rpow_sub hρ,Real.rpow_add hρ,factor,Real.mul_rpow ha.le hρ.le]
  exact le_of_eq (by field_simp; ring)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
