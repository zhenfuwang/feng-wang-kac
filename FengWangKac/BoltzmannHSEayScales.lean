import FengWangKac.BoltzmannHSEaxLayout

/-! # Varying scales for angular comparison and spatial enlargement -/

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


namespace Layout
variable (Δ : Layout ν₀)

def band (r : ℝ) := r^(-Δ.δ)

def split (r : ℝ) := r^(-Δ.a)

def range (r : ℝ) := r^(-Δ.d)

def inner (r : ℝ) := r^Δ.c

def wait (r : ℝ) := r^(-Δ.e)

def coarseRadius (r : ℝ) := r^Δ.q

def bound (M r : ℝ) := M*r^((1-Δ.d)*(Δ.α-(2+ν₀)))

theorem width_eq (hr : 0 < r) : Δ.range r * r = r^(1-Δ.d) := by
  rw [range,Real.rpow_sub hr,Real.rpow_one,Real.rpow_neg hr.le,
    div_eq_mul_inv,mul_comm]

theorem span_eq (hr : 0 < r) : 2*Δ.wait r * r^ν₀ = 2*r^(ν₀-Δ.e) := by
  rw [wait,mul_assoc,← Real.rpow_add hr,show -Δ.e + ν₀ = ν₀-Δ.e by ring]

theorem bound_eq (hr : 0 < r) (M : ℝ) :
    Δ.bound M r = M*(Δ.range r*r)^(Δ.α-(2+ν₀)) := by
  rw [bound,Δ.width_eq hr,Real.rpow_mul hr.le]

theorem band_large :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 1 ≤ Δ.band r :=
  (negative_large Δ.positive).eventually (eventually_ge_atTop 1)

theorem separated :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Separation (Δ.band r) (Δ.split r) (Δ.range r) r := by
  have hA : LowerOrder (fun r => 4*Δ.band r) (-Δ.a) :=
    ((Power.const 4).mul (Power.base (-Δ.δ))).small (by linarith [Δ.angular])
  have hL : LowerOrder (fun r => 16*Δ.split r) (-Δ.d) :=
    ((Power.const 16).mul (Power.base (-Δ.a))).small (by linarith [Δ.distant])
  have hu : LowerOrder (fun r => 32*Δ.range r*r) (1/2) :=
    (((Power.const 32).mul (Power.base (-Δ.d))).mul Power.linear).small (by linarith [Δ.small])
  filter_upwards [Δ.band_large,hA.unit,hL.unit,hu.unit,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0:ℝ) < 1))]
      with r hK hA hL hu hr hr'
  rw [← Real.sqrt_eq_rpow] at hu
  exact ⟨hK,hA,hL,hu,Real.sqrt_le_one.mpr hr',hr⟩

theorem enlarged :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 8*Δ.band r*r ≤ Δ.coarseRadius r :=
  ((((Power.const 8).mul (Power.base (-Δ.δ))).mul Power.linear).small
    (show Δ.q < 0 + -Δ.δ + 1 by linarith [Δ.coarse])).unit

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
