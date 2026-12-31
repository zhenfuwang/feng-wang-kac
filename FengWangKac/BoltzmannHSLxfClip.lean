import FengWangKac.BoltzmannHSLxfMean

/-! # Sampling without replacement by clipping general quadratic observables -/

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

variable {φ₀ ψ₀ : Velocity → ℝ}

def capped (P : Velocity → ℝ) (K : ℝ) (v : Velocity) :=
  max (-K) (min (P v) K)

theorem capped_meas (hp : Measurable φ₀) (K : ℝ) : Measurable (capped φ₀ K) :=
  measurable_const.max (hp.min measurable_const)

theorem capped_bound (P : Velocity → ℝ) (hK : 0 ≤ K) (v : Velocity) :
    |capped P K v| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem capped_error (hK : 0 ≤ K) (hε : 0 < ε)
    (hp : ∀ v, |φ₀ v| ≤ K + ε * bracket v ^ (2+δ)) (v : Velocity) :
    |φ₀ v - capped φ₀ K v| ≤ ε * bracket v ^ (2+δ) := by
  have h := abs_le.mp (hp v)
  have hn := bracket_pos v
  have he : 0 ≤ ε * bracket v ^ (2+δ) := by positivity
  unfold capped
  rw [abs_le]
  rcases le_total (φ₀ v) K with hu|hu
  · rw [min_eq_left hu]
    rcases le_total (-K) (φ₀ v) with hl|hl
    · rw [max_eq_right hl]
      constructor <;> linarith only [he]
    rw [max_eq_left hl]
    constructor <;> linarith only [he,h,hl]
  rw [min_eq_right hu,max_eq_right (by linarith : -K ≤ K)]
  constructor <;> linarith only [he,h,hu]

theorem sample_compare (hp : Measurable φ₀) (hq : Measurable ψ₀) (hk : 0 < (k:ℝ))
    (h : ∀ i : Fin n, Expected μ (fun V => |φ₀ (V i) - ψ₀ (V i)|) M)
    (ι : Fin k ↪ Fin n) :
    Expected μ (fun V => |sampleMean φ₀ (V ∘ ι) - sampleMean ψ₀ (V ∘ ι)|) M := by
  have hs := Expected.sum (u := fun i (V : Configuration n) => |φ₀ (V (ι i)) - ψ₀ (V (ι i))|)
    (b := fun _ => M) Finset.univ (fun i _ => h (ι i))
  have hh := hs.scale (inv_nonneg.mpr hk.le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hk.ne',one_mul] at hh
  have hm : Measurable (fun V : Configuration n => V ∘ ι) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine hh.mono (((sampleMean_meas hp _).comp hm).sub ((sampleMean_meas hq _).comp hm)).abs
    (fun _ => abs_nonneg _) fun V => ?_
  rw [sampleMean,sampleMean,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hk,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hk.le)

theorem sample_center (hF : ParticleLaw f₀ C₀ a₀ F) (hn : 0 < (n:ℝ))
    (hp : Measurable φ₀) (hb : ∀ v, |φ₀ v| ≤ B)
    (hk : 0 < (k:ℝ)) (hε : 0 < ε) (ι : Fin k ↪ Fin n) :
    Expected (ParticleFisher.law F)
      (fun V => |sampleMean φ₀ (V ∘ ι) - sampleMean φ₀ V|) (ε + (B+B)^2 / (ε*k)) := by
  haveI := particle_law_probability hF.integrable (hF.bounds.mono fun _ h => h.1) hF.mass
  have hh := (balanced_score hF hn hp hb).sample_error ι hk hε
  simp only [score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hk.ne'] at hh
  exact hh

end Late
end FengWangKac.Boltzmann
