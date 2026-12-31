import FengWangKac.BoltzmannHSEbtCompact

/-! # An integrable compact envelope uniform on a local Hölder patch -/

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
def coefficient (ν₀ A M r : ℝ) := 64 * bulk * M * r^3 * (A/2)^(-ν₀)

def deltaCost (G D L : ℝ) := 8*D+(L+1)*G

def compactPrice (ν₀ G D L A M δ ξ κ r : ℝ) (f : Velocity → ℝ) (x h w : Velocity) :=
  coefficient ν₀ A M r *
    (deltaCost G D L * (r^ξ * kernel f x (2+ν₀+ξ) w) +
      G * (r^δ * kernel f x (2+ν₀) w +
        ((M/κ*r^δ) * kernel f x (2+ν₀) w + increment f h w)))

def compactAllowance (ν₀ G D L A M δ ξ κ r : ℝ) :=
  coefficient ν₀ A M r *
    (deltaCost G D L * (r^ξ * allowance M (2+ν₀+ξ)) +
      G * (r^δ * allowance M (2+ν₀) + ((M/κ*r^δ) * allowance M (2+ν₀) + r*M)))

theorem coefficient_nn (hM : 0 ≤ M) (hr : 0 < r) (hA : 1 ≤ A) (ν₀ : ℝ) :
    0 ≤ coefficient ν₀ A M r := by
  have ht := bulk_pos
  unfold coefficient
  positivity

theorem deltaCost_nn (hG : 1 ≤ G) (hD : 0 < D) (hL : 1 ≤ L) :
    0 ≤ deltaCost G D L := by unfold deltaCost; positivity

theorem compactPrice_nn (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hG : 1 ≤ G) (hD : 0 < D)
    (hk : 0 < κ₀) (ξ : ℝ) (x h w : Velocity) :
    0 ≤ compactPrice ν₀ G D L A M δ ξ κ₀ r f x h w := by
  have ht := deltaCost_nn hG hD hs.long
  have hM := hf.nn
  have hr := hs.positive
  have h₁ := kernel_nn hf.basic x (2+ν₀+ξ) w
  have h₂ := kernel_nn hf.basic x (2+ν₀) w
  have h₃ := increment_nn f h w
  exact mul_nonneg (coefficient_nn hM hr hs.mid _) (by positivity)

theorem compactPrice_expected (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hG : 1 ≤ G) (hD : 0 < D)
    (hk : 0 < κ₀) (hx : ‖x‖ ≤ X) (hh : ‖h‖ ≤ r)
    (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀) :
    Expected volume (compactPrice ν₀ G D L A M δ ξ κ₀ r f x h)
      (compactAllowance ν₀ G D L A M δ ξ κ₀ r) := by
  have ht := deltaCost_nn hG hD hs.long
  have hM := hf.nn
  have hr := hs.positive
  have hv := hf.positive
  have h₁ := hf.kernel_expected hx (show 2+ν₀+ξ ∈ Ioo (0:ℝ) 3 by constructor <;> linarith)
  have h₂ := hf.kernel_expected hx (show 2+ν₀ ∈ Ioo (0:ℝ) 3 by constructor <;> linarith)
  exact ((((h₁.scale (show 0 ≤ r^ξ by positivity)).scale ht).add
    (((h₂.scale (show 0 ≤ r^δ by positivity)).add
      ((h₂.scale (show 0 ≤ M/κ₀*r^δ by positivity)).add
      (hf.increment_expected hh))).scale (zero_le_one.trans hG)))).scale
        (coefficient_nn hM hr hs.mid ν₀)

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
