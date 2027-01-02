import FengWangKac.BoltzmannEntropyCompactIncidence

/-! # Control of the smaller frequency by the energy on surrounding balls -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def vol (r : ℝ) := π*4/3*r^3

theorem vol_pos (hr : 0 < r) : 0 < vol r := by unfold vol; positivity

theorem average [IsProbabilityMeasure μ] (he : Expected μ (fun v => ‖v‖) I)
    (hJ : Expected volume (energy μ) J) (ζ : Velocity) (σ : Direction) (hr : 0 < r) :
    energy μ (splitFreq ζ σ).2 ≤ (vol r)⁻¹ * (∫ x, tube ζ r (energy μ) σ x) + 4*I*r := by
  let y := (splitFreq ζ σ).2
  have hi := (integrableOn_const (μ := volume) (s := closedBall y r) (C := (4*I*r))
    measure_closedBall_lt_top.ne)
  have hI : 0 ≤ I := (integral_nonneg (fun _ => norm_nonneg _)).trans he.le
  rw [tube,integral_indicator measurableSet_closedBall]
  have hh : ∀ x ∈ closedBall y r, energy μ y ≤ energy μ x+4*I*r := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hx
    exact (energy_modulus he y x).trans (by gcongr)
  have ha : IntegrableOn (fun x => energy μ x+4*I*r) (closedBall y r) :=
    hJ.integrable.integrableOn.add hi
  have h := setIntegral_mono_on
    (integrableOn_const (C := energy μ y) measure_closedBall_lt_top.ne) ha
    measurableSet_closedBall hh
  rw [integral_add hJ.integrable.integrableOn hi,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,volume_velocity_ball y hr.le] at h
  rw [← sub_le_iff_le_add,← div_eq_inv_mul,le_div_iff₀' (vol_pos hr)]
  unfold vol
  change _ * (energy μ y-_) ≤ _
  linarith only [h]

theorem small_average [IsProbabilityMeasure μ] (hb : b.Cutoff)
    (he : Expected μ (fun v => ‖v‖) I) (hJ : Expected volume (energy μ) J)
    (hε : 0 < ε) (hr : 0 < r) (hh : ∀ x, (angleLaw b e).real (hits ζ r x) ≤ ε) :
    (∫ σ, energy μ (splitFreq ζ σ).2 ∂angleLaw b e) ≤ (vol r)⁻¹*(ε*J)+4*I*r := by
  haveI := angleLaw_prob hb e
  have ha := ((incidence hb hJ hε.le hh).scale (inv_pos.mpr (vol_pos hr)).le).add
    (Expected.const (angleLaw b e) (4*I*r))
  exact (ha.mono (energy_cont.comp (split_continuous ζ).snd).measurable (fun _ =>
    energy_nn _ _) (fun σ => average he hJ ζ σ hr)).le

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
