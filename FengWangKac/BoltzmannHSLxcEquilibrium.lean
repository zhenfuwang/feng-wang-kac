import FengWangKac.BoltzmannHSLxcRecover

/-! # Zero collision defect determines a weak Fisher law up to null sets -/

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

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

open Relaxation

theorem weak_blur_equilibrium (hf : Density f₁) (hI : 0 ≤ I)
    (hi : ParticleFisherBound (tensorDensity (N := 1) f₁) I)
    (he : defect f₁ = 0) (ha : 0 < a) : Equilibrium (blur a f₁) := by
  obtain ⟨C,_,h⟩ := smooth_law
  obtain ⟨g,hl,hg⟩ := h f₁ I hf hI hi
  have hs (n) : Density (g n) ∧ PositiveDensity (g n) := by
    obtain ⟨_,_,_,_,_,hd,_⟩ := hg n
    exact ⟨Density.of_slice hd,hd.density⟩
  have hd := site_defect_limit (fun n => (hs n).1) hf hl
  rw [he] at hd
  exact limit_equilibrium (fun n => (hs n).2) ha hd
    (blur_point_limit hf (fun n => (hs n).1) ha hl)

theorem SecondLaw.matches (hf : SecondLaw f₁) (hI : 0 ≤ I)
    (hi : ParticleFisherBound (tensorDensity (N := 1) f₁) I)
    (he : defect f₁ = 0) (hT : 0 < T₀) (hs : SameMoments f₁ (Boltzmann.thermal T₀ w₀)) :
    f₁ =ᵐ[volume] Boltzmann.thermal T₀ w₀ := by
  let g := Boltzmann.thermal T₀ w₀
  have hg := thermal_density hT w₀
  obtain ⟨K,hK⟩ := blur_recovery hf.density hI hi
  obtain ⟨C,hC⟩ := thermal_translation hT w₀
  have hu (a : ℝ) (ha : 0 < a) : velocityL1 f₁ g ≤ (K+C)*(2*√a) := by
    have hh := hf.blur_eq (SecondLaw.thermal hT w₀) hs ha
      (weak_blur_equilibrium hf.density hI hi he ha)
      (blur_equilibrium hg (thermal_equilibrium _ _) ha)
    have hm := hK a ha
    rw [hh] at hm
    rw [add_mul]
    refine (Appendix.l1_triangle hf.density.integrable hg.integrable
      (blur_density hg ha).integrable).trans ?_
    rw [velocityL1_comm f₁,velocityL1_comm g]
    exact add_le_add hm (hC.approximate hg (continuous_thermal _ _) ha)
  have ht : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (ht.sqrt.const_mul 2).const_mul (K+C)
  rw [Real.sqrt_zero,mul_zero,mul_zero] at hh
  have hz : velocityL1 f₁ g = 0 := le_antisymm
    (ge_of_tendsto' hh fun n => hu _ (scale_pos n)) (velocityL1_nonneg _ _)
  have hd := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (hf.density.integrable.sub' hg.integrable).abs).mp hz
  exact hd.mono fun _ h => sub_eq_zero.mp (abs_eq_zero.mp h)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
