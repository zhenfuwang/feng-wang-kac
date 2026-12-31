import FengWangKac.BoltzmannHSLxfClip

/-! # Uniform sampling costs for unbounded momentum and energy tests -/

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

open JointEntropyPair Sharp Sums InformationTheory LongTime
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

variable {φ₀ ψ₀ : Velocity → ℝ}

def momentCost (δ M : ℝ) (F : Configuration n → ℝ) :=
  ∀ i : Fin n, Expected volume (fun V => bracket (V i)^(2+δ) * F V) M

theorem capped_sample (hF : ParticleLaw f₀ C₀ a₀ F) (hM : momentCost δ M F)
    (hK : 0 ≤ K) (hε : 0 < ε) (hm : Measurable φ₀)
    (hp : ∀ v, |φ₀ v| ≤ K + ε * bracket v ^ (2+δ))
    (hk : 0 < (k:ℝ)) (ι : Fin k ↪ Fin n) :
    Expected (ParticleFisher.law F)
      (fun V => |sampleMean φ₀ (V ∘ ι) - sampleMean (capped φ₀ K) (V ∘ ι)|) (ε*M) := by
  refine sample_compare hm (capped_meas hm K) hk (fun i => ?_) ι
  have hh : Expected (ParticleFisher.law F) (fun V => bracket (V i)^(2+δ)) M :=
    (particle_expected_iff hF).mpr (hM i)
  exact (hh.scale hε.le).mono
    ((hm.comp (measurable_pi_apply i)).sub
      ((capped_meas hm K).comp (measurable_pi_apply i))).abs
    (fun _ => abs_nonneg _) (fun V => capped_error hK hε hp _)

theorem sample_replacement (hδ : 0 < δ) (hε : 0 < ε) (M : ℝ)
    (hp : QuadraticTest φ₀ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k n : ℕ} {F : Configuration n → ℝ} {f₀ : Velocity → ℝ}
      {C₀ a₀ : ℝ}, ParticleLaw f₀ C₀ a₀ F → momentCost δ M F → 0 < (k:ℝ) →
      ∀ ι : Fin k ↪ Fin n, Expected (ParticleFisher.law F)
        (fun V => |sampleMean φ₀ (V ∘ ι) - sampleMean φ₀ V|) (ε + K/k) := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((hs.mul_const M).add hs).add (hs.mul_const M)
  simp only [zero_mul,zero_add] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hm' := scale_pos m
  obtain ⟨R,hR,hp'⟩ := quadratic_price hδ hm' B
  have hbound (v) : |φ₀ v| ≤ R + scale m * bracket v^(2+δ) :=
    (Real.norm_eq_abs _).symm.le.trans ((hp.bound v).trans (hp' v))
  refine ⟨(R+R)^2 / scale m,by positivity,fun {k n F f C a} hF hM hk ι => ?_⟩
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hn := hk.trans_le (Nat.cast_le.mpr hkn)
  have h₁ := capped_sample hF hM hR hm' hp.measurable hbound hk ι
  have h₂ := sample_center hF hn (capped_meas hp.measurable R)
    (capped_bound φ₀ hR) hk hm' ι
  have h₃ := capped_sample hF hM hR hm' hp.measurable hbound hn (Function.Embedding.refl _)
  have h₄ : Measurable (fun V : Configuration n => V ∘ ι) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ((h₁.add h₂).add h₃).trans ?_ |>.mono
    (((sampleMean_meas hp.measurable k).comp h₄).sub (sampleMean_meas hp.measurable n)).abs
    (fun _ => abs_nonneg _) ?_
  · rw [← div_div]
    linarith only [hm]
  intro V
  have hh := abs_sub_le (sampleMean φ₀ (V ∘ ι)) (sampleMean (capped φ₀ R) V)
    (sampleMean φ₀ V)
  rw [abs_sub_comm (sampleMean (capped φ₀ R) V)] at hh
  exact hh.trans (add_le_add (abs_sub_le _ _ _) le_rfl)

end Late
end FengWangKac.Boltzmann
