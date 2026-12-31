import FengWangKac.BoltzmannCapMassGeometry

/-! # Absorption of local, frozen and returning mass errors -/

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

def expense (N C P κ j ν₀ ρ R K A L : ℝ) :=
  N * L^6 * (R^j/ρ^κ) + C*(A^5/L+A^(-ν₀))*P +
    C*K^(-3-ν₀)*128*(R^j/ρ^j)

theorem Powers.small_errors (π₁ : Powers κ ν₀ j) (N C P : ℝ) :
    LowerOrder (fun ρ => expense N C P κ j ν₀ ρ (ρ^π₁.q) (ρ^(-π₁.k))
      (ρ^(-π₁.w)) (ρ^(-π₁.ℓ))) π₁.d := by
  have h₁ := (((Power.const N).mul ((Power.base (-π₁.ℓ)).pow 6)).mul
    ((Power.nested π₁.q j).div (Power.base κ))).small (δ := π₁.d)
    (by push_cast; linarith only [π₁.local_error])
  have h₂ := (((Power.const C).mul (((Power.base (-π₁.w)).pow 5).div
    (Power.base (-π₁.ℓ)))).mul (Power.const P)).small (δ := π₁.d)
    (by push_cast; linarith only [π₁.frozen_error])
  have h₃ := (((Power.const C).mul (Power.nested (-π₁.w) (-ν₀))).mul
    (Power.const P)).small (δ := π₁.d) (by linarith only [π₁.angle_error])
  have h₄ := ((((Power.const C).mul (Power.nested (-π₁.k) (-3-ν₀))).mul
    (Power.const 128)).mul ((Power.nested π₁.q j).div (Power.base j))).small (δ := π₁.d)
    (by linarith only [π₁.return_error])
  simpa only [expense,mul_add,add_mul] using (h₁.add (h₂.add h₃)).add h₄

theorem Powers.damping (π₁ : Powers κ ν₀ j) (hρ : 0 < ρ) (c : ℝ) :
    c/(ρ^(-π₁.η))^3 * (ρ^(-π₁.k))^(-ν₀) = c*ρ^π₁.d := by
  rw [← Real.rpow_mul_natCast hρ.le,← Real.rpow_mul hρ.le,π₁.drag,
    show -π₁.η*((3:ℕ):ℝ) = -(3*π₁.η) by push_cast; ring, Real.rpow_neg hρ.le,
    div_inv_eq_mul,neg_mul_neg,Real.rpow_add hρ]
  ring

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
