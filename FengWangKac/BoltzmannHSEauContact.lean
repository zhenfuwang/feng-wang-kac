import FengWangKac.BoltzmannHSEauBill

/-! # One step of the backward recursion for a spatial maximum -/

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


namespace Setup
variable (H₀ : Setup u ν₀ X t)

def residual (K L A η r k ε J : ℝ) :=
  H₀.quotient / K^3 * J + exp (-(H₀.drag K * k)) + H₀.fee L A η r k ε

theorem contact (hs : Separation K A L r) (hk : Kind r K ψ J) (hη : 0 < η)
    (hw : H₀.Budget L r k ε)
    (hz : H₀.B*r^2*(√r)^3 ≤ Z)
    (hZ : ∀ a ∈ Icc (t-2*k*r^ν₀) t, mass X u (8*K*r) a ≤ Z)
    (hτ : τ ∈ Icc (t-k*r^ν₀) t) :
    maximum X ψ u τ ≤ H₀.residual K L A η r k ε J * Z + H₀.levy k * r^(3+ν₀) := by
  have hr := hs.positive
  have hB := H₀.size
  have hs' : t-2*k*r^ν₀ ≤ τ-k*r^ν₀ := by linarith [hτ.1]
  have hk' := hw.scale
  have hτ' := sub_le_self τ (show 0 ≤ k*r^ν₀ by positivity)
  refine le_trans (H₀.compare hs hk hη (hw.starts.trans hs') hτ' hτ.2 hz
    (fun a ha => hZ a (Icc_subset_Icc hs' hτ.2 ha))) ?_
  rw [sub_sub_cancel,mul_div_cancel_right₀ _ (by positivity : r^ν₀ ≠ 0),residual,
    add_mul _ (H₀.fee L A η r k ε),add_assoc]
  exact add_le_add_left (H₀.bill hs hη hw (le_trans (by positivity) hz) hs' hτ.2) _

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
