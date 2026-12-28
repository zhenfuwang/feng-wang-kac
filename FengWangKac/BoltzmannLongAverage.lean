import FengWangKac.BoltzmannLongCubic

/-! # Extraction of a relaxing sequence from the time-averaged L¹ theorem -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def Averaged (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) :=
  Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, velocityL1 (u t) g) / T) atTop (𝓝 0)

theorem continuous_distance (h : Regular b γ u) (hg : PositiveDensity g) (ht : 0 ≤ T) :
    ContinuousOn (fun t => velocityL1 (u t) g) (Icc 0 T) := by
  obtain ⟨c,C,a,A,L,hu⟩ := h T ht
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity hu.initial.bounds.decay).const_mul C
  refine continuousOn_of_dominated (F := fun t v => |u t v - g v|) ?_ ?_
    (hi.add hg.integrable) ?_
  · exact fun t ht' => ((hu.slice t ht').density.integrable.sub hg.integrable).abs.aestronglyMeasurable
  · intro t ht'
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_abs,Pi.add_apply]
    have hp := hu.slice t ht'
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_pos (hp.density.pos v)).trans_le (hp.bounds.upper v)) (abs_of_pos (hg.pos v)).le)
  exact ae_of_all _ fun v => ((hu.continuous_time v).sub continuousOn_const).abs

theorem average_hit (hc : ∀ T, 0 ≤ T → ContinuousOn H (Icc 0 T))
    (hp : ∀ t, 0 ≤ H t)
    (h : Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, H t) / T) atTop (𝓝 0))
    (hR : 0 ≤ R) (he : 0 < ε) : ∃ t, R ≤ t ∧ H t < ε := by
  obtain ⟨T,hT,hm⟩ := ((eventually_gt_atTop (2*R)).and (h.eventually
    (gt_mem_nhds (half_pos he)))).exists
  have ht : R ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have h₁ : IntervalIntegrable H volume 0 R := (hc R hR).intervalIntegrable_of_Icc hR
  have h₂ : IntervalIntegrable H volume R T := ((hc T ht'.le).mono (Icc_subset_Icc hR le_rfl)).intervalIntegrable_of_Icc ht
  by_contra! ha
  have hb := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := ε))
    h₂ (fun t ht' => ha t ht'.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  have hx : 0 ≤ ∫ t in (0:ℝ)..R, H t := intervalIntegral.integral_nonneg hR (fun t _ => hp t)
  have hz := (div_lt_iff₀ ht').mp hm
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at hz
  linarith only [hx,hz,hb,mul_lt_mul_of_pos_right hT he]

theorem Averaged.sequence (h : Averaged u g) (hu : Regular b γ u) (hg : PositiveDensity g) :
    ∃ times : ℕ → ℝ, Tendsto times atTop atTop ∧
      Tendsto (fun i => velocityL1 (u (times i)) g) atTop (𝓝 0) := by
  have hh (i : ℕ) := average_hit (fun _ ht => continuous_distance hu hg ht)
    (fun t => velocityL1_nonneg (u t) g) h (Nat.cast_nonneg i)
    (by positivity : (0:ℝ) < 1/((i:ℝ)+1))
  choose times ht hi using hh
  exact ⟨times,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    squeeze_zero (fun _ => velocityL1_nonneg _ _) (fun i => (hi i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

end LongTime

end FengWangKac.Boltzmann
