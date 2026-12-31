import FengWangKac.BoltzmannRadialTraceGlobal

/-! # Collision frequencies from the masses of larger balls -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def truncated (r : ℝ) (w v : Velocity) := min (field r w v) 1

theorem truncated_nn (hr : 0 < r) (w v : Velocity) : 0 ≤ truncated r w v :=
  le_min (field_nn hr w v) zero_le_one

theorem truncated_high (hL : 1 ≤ L) (hC : 0 ≤ C) (w : Velocity)
    (r : ℝ) (f : Velocity → ℝ) :
    above volume (truncated r w) f L ≤ C*L^(-(3:ℝ)) := by
  have he : {v | L < truncated r w v} = ∅ := by
    ext v
    exact iff_of_false (not_lt.mpr ((min_le_right _ _).trans hL)) (notMem_empty _)
  rw [above,he,setIntegral_empty]
  have h := one_pos.trans_le hL
  positivity

theorem truncated_low (hf : Density f) (hr : 0 < r)
    (hm : ∀ R ≥ r, (∫ v in closedBall w R, f v) ≤ C*R^2*(R/r)^α)
    (hL : L ∈ Ioc (0:ℝ) 1) :
    above volume (truncated r w) f L ≤ C*r^2*L^(-(2+α)) := by
  have hp := hL.1
  have hh : above volume (truncated r w) f L ≤ above volume (field r w) f L :=
    setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ fun v => hf.nonneg v)
      (Eventually.of_forall fun _ hv => lt_of_lt_of_le hv (min_le_left _ _))
  refine (hh.trans ((field_bound hf hr hp w).trans (hm _ ((le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right hr.le hL.2))))).trans_eq ?_
  rw [div_right_comm,div_self hr.ne',one_div,Real.inv_rpow hp.le,
    Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_two]
  field_simp

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
