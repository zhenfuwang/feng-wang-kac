import FengWangKac.BoltzmannWeakAngular
import FengWangKac.BoltzmannMomentForm

/-! # Quantitative weak error for omitted grazing collisions -/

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

theorem Angular.folded_of_le (hb : b.Folded) (hle : ∀ s, b₁ s ≤ b s) : b₁.Folded :=
  fun s hs => hb s (((b₁.nonneg s).lt_of_ne hs.symm).trans_le (hle s)).ne'

theorem Curvature.nonneg (h : Curvature ψ A) : 0 ≤ A :=
  (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (h 0)

theorem Curvature.pair_bound (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (p : Pair) :
    ‖weakPair b ψ p‖ ≤ 2*A*b.betaTwo*energy p := by
  rw [weakPair,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have hi := (b.second_integrable (incoming p)).const_mul (3*A*speed p^2)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi
    (ae_of_all _ (h.weakAngle hd hb p))) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [integral_const_mul,b.second_integral]
  linarith only [mul_le_mul_of_nonneg_left
    (show 3*speed p^2 ≤ 8*energy p by linarith [speed_sq p,energy_nonneg p])
    (mul_nonneg h.nonneg b.second_pos.le)]

theorem Curvature.pair_error (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (hle : ∀ s, b₁ s ≤ b s) (p : Pair) :
    ‖weakPair b ψ p - weakPair b₁ ψ p‖ ≤ 2*A*(b.betaTwo-b₁.betaTwo)*energy p := by
  rw [weakPair,weakPair,← mul_sub,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    ← integral_sub (h.angle_integrable hd hb p) (h.angle_integrable hd
      (Angular.folded_of_le hb hle) p)]
  have hi := b.second_integrable (incoming p)
  have hj := b₁.second_integrable (incoming p)
  have hk := (hi.sub' hj).const_mul (3*A*speed p^2)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hk
    (ae_of_all _ (h.angle_difference hd hb hle p))) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [integral_const_mul,integral_sub hi hj,b.second_integral,b₁.second_integral]
  linarith only [mul_le_mul_of_nonneg_left
    (show 3*speed p^2 ≤ 8*energy p by linarith [speed_sq p,energy_nonneg p])
    (mul_nonneg h.nonneg (sub_nonneg.mpr (Angular.beta_mono hle)))]

variable [IsProbabilityMeasure μ]

theorem HasEnergy.pair_integrable (h : HasEnergy μ) : Integrable energy (μ.prod μ) :=
  (h.integrable.comp_fst μ).add (h.integrable.comp_snd μ)

theorem HasEnergy.pair_energy (h : HasEnergy μ) :
    (∫ p, energy p ∂μ.prod μ) = 6*temperature μ := by
  unfold energy temperature
  rw [integral_add (h.integrable.comp_fst μ) (h.integrable.comp_snd μ)]
  have he := integral_fun_fst (μ := μ) (ν := μ) (fun v => ‖v‖^2)
  have he' := integral_fun_snd (μ := μ) (ν := μ) (fun v => ‖v‖^2)
  simp [measureReal_def] at he he'
  rw [he,he']
  ring

theorem Curvature.weak_integrable (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (hm : HasEnergy μ) : Integrable (weakPair b ψ) (μ.prod μ) :=
  (hm.pair_integrable.const_mul _).mono' (weakPair_measurable b hd.continuous).aestronglyMeasurable
    (ae_of_all _ (h.pair_bound hd hb))

theorem Curvature.rate_error (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (hb : b.Folded) (hle : ∀ s, b₁ s ≤ b s) (hm : HasEnergy μ) :
    ‖weakRate b μ ψ - weakRate b₁ μ ψ‖ ≤ 12*A*temperature μ*(b.betaTwo-b₁.betaTwo) := by
  rw [weakRate,weakRate,← integral_sub (h.weak_integrable hd hb hm)
    (h.weak_integrable hd (Angular.folded_of_le hb hle) hm)]
  refine (norm_integral_le_of_norm_le (hm.pair_integrable.const_mul _)
    (ae_of_all _ (h.pair_error hd hb hle))).trans_eq ?_
  rw [integral_const_mul,hm.pair_energy]
  ring

end FengWangKac.Boltzmann
