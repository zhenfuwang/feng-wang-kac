import FengWangKac.BoltzmannDelayedMaximum

/-! # The largest excess over each linear slope at a possible first loss -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem logarithmic (hη : 0 < η) (hα : α < 2/A) (hc : 0 < c)
    (h : η * ((2:ℝ)^(2/A-α)-1) < exp M * c^(γ+4)) :
    log (η*((2:ℝ)^(2/A-α)-1)) + (γ+4)*log c⁻¹ < M := by
  have hp : 0 < (2:ℝ)^(2/A-α)-1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα))
  have hi := Real.log_lt_log (mul_pos hη hp) h
  rw [Real.log_mul (exp_pos M).ne' (Real.rpow_pos_of_pos hc _).ne',
    Real.log_exp,Real.log_rpow hc] at hi
  rw [Real.log_inv]
  linarith only [hi]

/-- The largest excess is attained at a finite index. Its logarithmic
lower bound is uniform in the cutoff multiplier. -/
theorem log_loss (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ H > (0:ℝ), ∃ η > (0:ℝ), ∀ α ∈ Ioo (0:ℝ) (2/(-γ-2)), ∀ c > (0:ℝ),
        ∃ n, (∀ k, offset b γ (-γ-2) u s H c α k ≤ offset b γ (-γ-2) u s H c α n) ∧
          log (η*((2:ℝ)^(2/(-γ-2)-α)-1)) + (γ+4)*log c⁻¹ <
            offset b γ (-γ-2) u s H c α n := by
  obtain ⟨s,hs,hp,hh⟩ := slope_obstruction hl hf hb hν hγ hg hd hn
  refine ⟨s,hs,hp,fun H hH => ?_⟩
  obtain ⟨η,hη,h⟩ := hh H hH
  refine ⟨η,hη,fun α hα c hc => ?_⟩
  obtain ⟨n,h₀⟩ := maximum hl hs.1.le (show 0 < -γ-2 by linarith only [S.below])
    (by ring) hH hc hα.1
  exact ⟨n,fun k => sub_le_iff_le_add.mpr (h₀ k),
    logarithmic hη hα.2 hc (h α hα.2 c hc _ h₀)⟩

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
