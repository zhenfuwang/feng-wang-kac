import FengWangKac.BoltzmannHSEbyRaise

/-! # Finite iteration up to spatial exponent one half -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
namespace Plan
variable (Δ : Plan ν₀)

def orderAt (n : ℕ) := min (1/2) (ν₀^2/4000000+n*(Δ.gain/2))

theorem initial : Δ.orderAt 0 = ν₀^2/4000000 := by
  simp only [orderAt,Nat.cast_zero,zero_mul,add_zero]
  exact min_eq_right (by nlinarith [Δ.positive,Δ.below])

theorem target (n : ℕ) : Δ.orderAt n ∈ Ioc (0:ℝ) (1/2) := by
  have hv := Δ.positive
  have hg := Δ.raise
  exact ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩

theorem step (n : ℕ) :
    Δ.orderAt (n+1) ∈ Ioc (0:ℝ) (Δ.orderAt n + Δ.gain/2) := by
  refine ⟨(Δ.target _).1,?_⟩
  unfold orderAt
  push_cast
  rcases le_total (1/2) (ν₀^2/4000000+n*(Δ.gain/2)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (half_pos Δ.raise).le)
  rw [min_eq_right h]
  exact (min_le_right _ _).trans_eq (by ring)

theorem reaches : ∃ n : ℕ, Δ.orderAt n = 1/2 := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((1/2)/(Δ.gain/2))
  refine ⟨n,min_eq_left ?_⟩
  exact ((div_le_iff₀ (half_pos Δ.raise)).mp hn).trans
    (le_add_of_nonneg_left (by positivity))

theorem iteration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ RegularTimes u X (Δ.orderAt n) := by
  induction n generalizing X with
  | zero =>
    rw [Δ.initial]
    exact regular_ae hl hb hu hγ hX
  | succ n ih =>
    filter_upwards [ih (show 0 ≤ X+7 by linarith)] with t ht
    exact enlarge_order hl hb hu hγ hX Δ (Δ.target n) (Δ.step n) ht

end Plan

theorem half_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ RegularTimes u X (1/2) := by
  let Δ := plan hb.exponent.1 hu
  obtain ⟨n,hn⟩ := Δ.reaches
  rw [← hn]
  exact Δ.iteration hl hb hu hγ hX n

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
