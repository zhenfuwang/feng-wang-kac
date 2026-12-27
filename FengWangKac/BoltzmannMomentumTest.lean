import FengWangKac.BoltzmannMomentumLimit
import FengWangKac.BoltzmannMaxwellTheorem

/-! # A bounded cosine test of the conserved total momentum -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def momentumTest (ξ : Velocity) (V : Configuration n) :=
  (wave ξ (momentumEnergy V).1).re

theorem momentumTest_continuous (ξ : Velocity) :
    Continuous (momentumTest (n := n) ξ) :=
  Complex.continuous_re.comp ((continuous_wave ξ).comp contDiff_momentumEnergy.continuous.fst)

theorem momentumTest_bound (ξ : Velocity) (V : Configuration n) :
    ‖momentumTest ξ V‖ ≤ 1 :=
  (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans_eq (wave_norm _ _))

theorem momentumTest_integral (hi : Integrable F) (hp : 0 ≤ᵐ[volume] F) (ξ : Velocity) :
    (∫ V, momentumTest ξ V * F V) =
      ∫ p, (wave ξ p.1).re ∂momentumEnergyLaw F := by
  rw [← ParticleFisher.integral_law hi hp,momentumEnergyLaw]
  exact (integral_map (μ := ParticleFisher.law F) contDiff_momentumEnergy.continuous.measurable.aemeasurable
      (Complex.continuous_re.comp ((continuous_wave ξ).comp continuous_fst)).aestronglyMeasurable).symm

theorem wave_sum (V : Configuration n) (ξ : Velocity) :
    wave ξ (momentumEnergy V).1 = ∏ i, wave ξ (V i) := by
  simp only [momentumEnergy,wave,sum_inner,phase,← Finset.sum_neg_distrib,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem momentumTest_tensor (hf : PositiveDensity f) (n : ℕ) (ξ : Velocity) :
    (∫ V : Configuration n, momentumTest ξ V * tensorDensity f V) =
      (fourier (velocityLaw f) ξ ^ n).re := by
  let ν := Measure.pi (fun _ : Fin n => (hf.law : Measure Velocity))
  have hi : Integrable (fun V => wave ξ (momentumEnergy V).1) ν :=
    Integrable.of_bound ((continuous_wave ξ).comp contDiff_momentumEnergy.continuous.fst
      ).aestronglyMeasurable 1 (ae_of_all _ fun _ => (wave_norm _ _).le)
  rw [← ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le),hf.tensor_law]
  change (∫ V, Complex.reCLM (wave ξ (momentumEnergy V).1) ∂ν) = _
  rw [Complex.reCLM.integral_comp_comm hi]
  simp_rw [wave_sum]
  unfold ν
  rw [integral_fintype_prod_eq_prod (fun _ v => wave ξ v),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rfl

theorem momentumTest_law (hf : PositiveDensity f) (hF : ParticleLaw f C a F) (ξ : Velocity) :
    (∫ V, momentumTest ξ V * F V) = (fourier (velocityLaw f) ξ ^ n).re := by
  rw [momentumTest_integral hF.integrable (hF.bounds.mono fun _ hv => hv.1),hF.joint,
    ← momentumTest_integral (tensorDensity_integrable hf.integrable)
      (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le),momentumTest_tensor hf]

end FengWangKac.Boltzmann
