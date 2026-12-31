import FengWangKac.BoltzmannHSLxeProfile

/-! # The sample moment deviation is integrable under conditional laws -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Late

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

open JointEntropyPair Sharp Sums InformationTheory LongTime KacFisherPropagation
open ParticleFI ParticleFI.Marginal Continuation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {m : ℕ} {j₁ : Fin n} {i₁ i₂ : Fin m}
variable {ξ₀ : Velocity} {h₁ h₂ g₁ g₂ : Velocity → ℝ}
variable {M₀ M₁ M₂ K₁ K₂ δ₀ c₀ a₀ B : ℝ}
variable {L₁ L₂ : Configuration n → ℝ}
variable {V₁ V₂ : Configuration m}
variable {V₃ : Fin n → Configuration n → ℝ}
variable {μ : Measure (Configuration n)}
variable {q₁ q₂ : Pair → ℝ}

variable {hf : PositiveDensity f₀}
variable {H₀ : Configuration n → ℝ}

theorem sampleKinetic_nonneg (Y : Configuration n) : 0 ≤ sampleKinetic Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem sampleBulk_bound (hn : 0 < (n:ℝ)) (Y : Configuration n) :
    ‖sampleBulk Y‖ ≤ 1 + sampleKinetic Y := by
  rw [sampleBulk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    ← div_eq_inv_mul,sampleKinetic,← div_self hn.ne',← add_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hn.le
  have he := Finset.sum_le_sum (s := Finset.univ)
    (show ∀ i ∈ Finset.univ, ‖Y i‖ ≤ 1 + ‖Y i‖^2 from fun i _ => by
      nlinarith only [sq_nonneg (‖Y i‖-1),sq_nonneg ‖Y i‖])
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul] using he

theorem profile_dev_int (hQ : Profile F hf h₁ q₁) (hm : Measurable f₀) (hδ : 0 < δ)
    (hi : Integrable (fun v => bracket v^(2+δ) * singleDensity f₀ h₁ v))
    (f : Velocity → ℝ) : Integrable (fun Y => deviation f Y * F Y) := by
  have hs := profile_high_energy hQ hm hδ hi
  have he := (profile_energy hQ hs).1
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (by norm_num : 0 < 2).trans_le hQ.count)
  have hh := hQ.particle.integrable_left
  refine ((hh.const_mul (1 + ‖bulk f‖ + |LongTime.kinetic f|)).add'' (he.const_mul 2)).mono'
    ((deviation_meas f n).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards [hQ.particle.nonneg] with Y hY
  rw [Real.norm_of_nonneg (mul_nonneg (deviation_nonneg _ _) hY)]
  have hd : deviation f Y ≤ 1 + ‖bulk f‖ + |LongTime.kinetic f| + 2 * sampleKinetic Y := by
    unfold deviation
    have hu := abs_sub (sampleKinetic Y) (LongTime.kinetic f)
    rw [abs_of_nonneg (sampleKinetic_nonneg Y)] at hu
    linarith only [sampleBulk_bound hn Y,norm_sub_le (sampleBulk Y) (bulk f),hu]
  exact (mul_le_mul_of_nonneg_right hd hY).trans_eq (by ring)

end Late
end FengWangKac.Boltzmann
