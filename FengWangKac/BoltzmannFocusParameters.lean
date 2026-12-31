import FengWangKac.BoltzmannFocusErrors

/-! # Choosing a scale ratio for the localized comparison -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable (w₀ : Indices κ ν₀)

theorem Indices.geometry (hY : 1 ≤ Y) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Geometry Y (ρ^(-1:ℝ)) (ρ^(-w₀.k)) (ρ^(-w₀.j))
      (ρ^(-w₀.ℓ)) (ρ^(-w₀.q)) := by
  have h₁ := ((Power.const (64*Y)).mul (Power.base (-w₀.k))).small
    (δ := -1) (by linarith only [w₀.band.2])
  have h₂ := ((Power.const 16).mul (Power.base (-w₀.j))).small
    (δ := -w₀.ℓ) (by linarith only [w₀.split])
  have h₃ := ((Power.const 16).mul (Power.base (-w₀.ℓ))).small
    (δ := -w₀.q) (by linarith only [w₀.spread])
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,h₁.unit,h₂.unit,h₃.unit] with ρ hr ha hl hq
  refine ⟨hY,?_,ha,?_,hl,hq⟩
  · exact (Real.rpow_zero ρ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2
      (by linarith only [w₀.band.1]))
  exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith only [w₀.aperture])

theorem Indices.localize (P : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), (1/(ρ^(-1:ℝ))^2)^w₀.n * remoteSize P (ρ^(-1:ℝ)) κ < ρ^w₀.m := by
  have ht := ((((Power.const 1).div ((Power.base (-1)).pow 2)).pow w₀.n).mul
    ((Power.const P).mul (Power.nested (-1) κ))).small (δ := w₀.m)
    (by push_cast; linarith only [w₀.tail])
  filter_upwards [self_mem_nhdsWithin,ht _ (by norm_num : (0:ℝ) < 1/2)] with ρ hr h
  exact lt_of_le_of_lt h (mul_lt_of_lt_one_left
    (Real.rpow_pos_of_pos (mem_Ioi.mp hr) _) (by norm_num))

theorem Indices.attenuation (hd : 0 < d) (hδ : 0 < δ) (hν : 0 < ν₀) (hp : 0 < P) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), exp (-(d/2*(ρ^(-w₀.k))^(-ν₀)*δ*(ρ^(-1:ℝ))^ν₀)) *
      remoteSize P (ρ^(-1:ℝ)) κ ≤ ρ^w₀.m := by
  have ht := exponential_small (sub_pos.mpr (mul_lt_of_lt_one_left hν w₀.band.2))
    (show 0 < d/2*δ by positivity) (w₀.m+κ)
  filter_upwards [self_mem_nhdsWithin,ht _ (inv_pos.mpr hp)] with ρ hr h
  have hh := mem_Ioi.mp hr
  rw [← Real.rpow_mul hh.le,← Real.rpow_mul hh.le,neg_mul_neg,neg_one_mul,
    mul_right_comm _ _ δ,mul_assoc (d/2*δ),← Real.rpow_add hh,
    show w₀.k*ν₀+ -ν₀ = -(ν₀-w₀.k*ν₀) by ring,remoteSize,← Real.rpow_mul hh.le,neg_one_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ P*ρ^(-κ))).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_neg hh.le]
  field_simp

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
