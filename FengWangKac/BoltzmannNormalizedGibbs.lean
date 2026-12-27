import FengWangKac.BoltzmannRareCluster
import FengWangKac.BoltzmannMeasureGibbs
import FengWangKac.BoltzmannDensityKL

/-! # Localized Gibbs bounds with normalized entropy and the inverse sample size -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

open Sharp.Rosenthal

def entropyScale (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  normalizedEntropy F (tensorDensity f) + (n:ℝ)⁻¹

theorem entropyScale_nonneg (hF : EntropyPair F (tensorDensity f)) : 0 ≤ entropyScale F f :=
  add_nonneg hF.entropy_nonneg (by positivity)

theorem expectation_law (hF : EntropyPair F (tensorDensity f)) (Z : Configuration n → ℝ) :
    expectation F Z = ∫ V, Z V ∂ParticleFisher.law F := by
  rw [expectation,ParticleFisher.integral_law hF.integrable_left hF.nonneg]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem expected_upper (hF : EntropyPair F (tensorDensity f))
    (h : Expected (ParticleFisher.law F) Z C) (hY : Integrable (fun V => F V * Y V))
    (he : ∀ V, Y V ≤ Z V) : expectation F Y ≤ C := by
  have hi : Integrable (fun V => F V * Z V) :=
    ParticleFisher.integrable_law hF.integrable_left hF.nonneg h.integrable
  refine le_trans (b := expectation F Z) (integral_mono_ae hY hi ?_) ?_
  · filter_upwards [hF.nonneg] with V hv
    exact mul_le_mul_of_nonneg_left (he V) hv
  rw [expectation_law hF]
  exact h.le

theorem normalized_gibbs (hn : 0 < n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (hs : 0 < s)
    (hS : MeasurableSet S) (hm : Measurable Z) (hp : ∀ V, 0 ≤ Z V)
    (hC : 0 ≤ C)
    (he : Expected (law (hf.law : Measure Velocity) n)
      (S.indicator (fun V => exp (s * (n * Z V)))) C) :
    Expected (ParticleFisher.law F) (S.indicator Z) ((1+C)/s * entropyScale F f) := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  obtain ⟨hk,ht⟩ := particle_kl hF
  rw [hf.tensor_law] at hk ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [← mul_assoc s] at he
  refine (localized_gibbs hk (mul_pos hs hn') hS hm hp he).trans ?_
  have hd := ENNReal.toReal_nonneg.trans_eq ht
  rw [ht,entropyScale,normalizedEntropy,div_mul_eq_mul_div]
  field_simp
  linarith only [mul_nonneg hC hd]

theorem ShellDensity.rare (h : ShellDensity f a m L) (hs : ClusterScale (crowdFactor a L) r)
    (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      ((crowded (r^4) (r^10)).indicator (ballMass (r^4))) (5/4 * entropyScale F f) := by
  have hu := normalized_gibbs hn h.density hF one_pos (crowded_measurable (r^4) (r^10))
    (ballMass_measurable (r^4)) (fun V => (ballMass_bounds hn _ V).1)
    (by norm_num : (0:ℝ) ≤ 1/4) (by simpa only [one_mul] using h.rare_exp hs hn he)
  norm_num at hu ⊢
  exact hu

theorem RegularSlice.rare (h : RegularSlice f a m L) (hs : ClusterScale (crowdFactor a L) r)
    (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      ((crowded (r^4) (r^10)).indicator (ballMass (r^4))) (5/4 * entropyScale F f) :=
  ShellDensity.rare h.shellDensity hs hn he hF

end FengWangKac.Boltzmann
