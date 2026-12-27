import FengWangKac.BoltzmannThermalTest
import FengWangKac.BoltzmannProfile

/-! # Joint limit of angular and probability integrals in the weak collision term -/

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

theorem Curvature.pair_limit (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (p : Pair) :
    Tendsto (fun ε => weakPair (angleCut b ε) ψ p) (𝓝[>] (0:ℝ)) (𝓝 (weakPair b ψ p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((angleTail_limit hb).const_mul (2*A)).mul_const (energy p)
  rw [mul_zero,zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) ht
  rw [norm_sub_rev]
  exact h.pair_error hd hb (angleCut_le b ε) p

theorem Curvature.rate_bound [IsProbabilityMeasure μ] (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (hm : HasEnergy μ) :
    ‖weakRate b μ ψ‖ ≤ 12*A*temperature μ*b.betaTwo := by
  refine (norm_integral_le_of_norm_le (hm.pair_integrable.const_mul (2*A*b.betaTwo))
    (ae_of_all _ (h.pair_bound hd hb))).trans_eq ?_
  rw [integral_const_mul,hm.pair_energy]
  ring

theorem integrable_bell_pair_energy (ha : 0 < a) (C : ℝ) :
    Integrable (fun p => product (bell C (1/(2*a))) (bell C (1/(2*a))) p * energy p) := by
  have hi : Integrable (bell C (1/(2*a))) :=
    (gaussian_integrable_velocity (by positivity)).const_mul C
  have hj := thermal_bell_integrable ha (thermal_proxy ha).integrable_energy C
  refine ((hj.mul_prod hi).add (hi.mul_prod hj)).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply,product,energy]
  ring

theorem weakRate_integral (hf : PositiveDensity f) (b : Angular) (ψ : Velocity → ℝ) :
    weakRate b (velocityLaw f) ψ = ∫ p, product f f p * weakPair b ψ p :=
  pairReference_integral hf _

theorem GaussianApproximation.weak_rate (ha : 0 < a)
    (h : GaussianApproximation u f c C (1/(2*a)) A)
    (hb : b.Folded) (hψ : TestBound ψ K) :
    Tendsto (fun ε => weakRate (angleCut b ε) (velocityLaw (u ε)) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (weakRate b (velocityLaw f) ψ)) := by
  have hd : Curvature ψ K := hψ.second
  rw [weakRate_integral h.density]
  refine Tendsto.congr' (f₁ := fun ε => ∫ p, product (u ε) (u ε) p * weakPair (angleCut b ε) ψ p)
    (h.approx.mono fun _ he => (weakRate_integral he.1 _ _).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_bell_pair_energy ha C).const_mul (2*K*b.betaTwo)) ?_
  · filter_upwards [h.approx] with ε he
    exact (he.1.integrable.mul_prod he.1.integrable).aestronglyMeasurable.mul
      (weakPair_measurable _ hψ.smooth.continuous).aestronglyMeasurable
  · filter_upwards [h.approx] with ε he
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (product_pos he.1 p).le,bell_product]
    refine (mul_le_mul (he.2.pair_upper p)
      (hd.pair_bound hψ.smooth (angleCut_folded hb ε) p)
      (norm_nonneg _) ((product_pos he.1 p).le.trans (he.2.pair_upper p))).trans ?_
    have he' := Angular.beta_mono (angleCut_le b ε)
    rw [mul_left_comm (2*K*b.betaTwo)]
    have hp := hψ.nonneg
    have he₀ := energy_nonneg p
    have hB : 0 ≤ pairBell (1/(2*a)) p := (exp_pos _).le
    gcongr
  filter_upwards with p
  exact ((h.limit p.1).mul (h.limit p.2)).mul (hd.pair_limit hψ.smooth hb p)

end FengWangKac.Boltzmann
