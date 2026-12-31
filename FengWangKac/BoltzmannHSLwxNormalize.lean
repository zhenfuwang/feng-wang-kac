import FengWangKac.BoltzmannHSLwxKernel

/-! # Mean Fisher information of normalized conditional densities -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

theorem normalized_cost (hm : Measurable (Function.uncurry B₁))
    (hd : rowMass B₁ =ᵐ[volume] P₀) (hf : FisherLaw P₀ I) (hc : MeanCost volume B₁ K) :
    MeanCost (blockLaw P₀) (normalized B₁) K := by
  obtain ⟨J,hJ,he,hb⟩ := hc
  let R W := (rowMass B₁ W)⁻¹ * J W
  have hr : Measurable R := (rowMass_meas hm).inv.mul hJ
  have hR : ∀ᵐ W ∂volume, 0 ≤ R W * P₀ W ∧ R W * P₀ W ≤ J W := by
    filter_upwards [hd,hb,hf.nonneg] with W hW hb hp
    unfold R
    rw [hW]
    rcases hp.eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      exact ⟨le_rfl,hb.1⟩
    rw [mul_comm _ (P₀ _),← mul_assoc,mul_inv_cancel₀ hz.ne',one_mul]
    exact ⟨hb.1,le_rfl⟩
  have hi : Integrable (fun W => R W * P₀ W) :=
    he.integrable.mono' (hr.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (hR.mono fun _ hw => by rw [Real.norm_of_nonneg hw.1]; exact hw.2)
  refine ⟨R,hr,⟨?_,?_⟩,?_⟩
  · rw [blockLaw,integrable_withDensity_iff_integrable_smul₀'
      hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply hi.congr
    filter_upwards [hf.nonneg] with W hw
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul,mul_comm]
  · rw [hf.integral]
    exact (integral_mono_ae hi he.integrable (hR.mono fun _ hw => hw.2)).trans he.le
  rw [blockLaw,ae_withDensity_iff' hf.integrable.aemeasurable.ennreal_ofReal]
  filter_upwards [hd,hb] with W hW hb hne
  have hp : 0 < rowMass B₁ W := by rw [hW]; exact ENNReal.ofReal_ne_zero_iff.mp hne
  refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) hb.1,?_⟩
  unfold normalized
  simp only [if_pos hp]
  exact hb.2.scale (inv_nonneg.mpr hp.le)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
