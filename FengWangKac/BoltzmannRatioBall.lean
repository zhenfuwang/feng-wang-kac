import FengWangKac.BoltzmannGainQuotient

/-! # Local integrability of gain ratios and a bound on each column of the square quotient -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

open Metric

theorem LogSlice.marginal_upper (h : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (v : Velocity) : gainMarginal W f v ≤ collisionBound C a K := by
  rw [gainMarginal,collisionBound,← integral_const_mul]
  refine integral_mono (h.gain_row hw v)
    ((gaussian_integrable_velocity h.bounds.decay).const_mul _) ?_
  intro w
  simp only [mul_assoc]
  exact (h.bounds.gain hw _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pairBell_right h.bounds.decay (v,w)) (sq_nonneg _)) hw.nonneg)

theorem LogSlice.local_ratio (h : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (hv : ‖v‖ ≤ R) : marginalRatio W f v ≤ collisionBound C a K / gaussianFloor c A R := by
  have he := h.marginal_upper hw v
  exact (div_le_div_of_nonneg_right he (h.density.pos v).le).trans
    (div_le_div_of_nonneg_left ((gainMarginal_nonneg W h.density v).trans he)
      (h.bounds.floor_pos R) (h.bounds.local_floor hv))

theorem measurable_marginalRatio (W : Rate) (hf : Measurable f) :
    Measurable (marginalRatio W f) := (gainMarginal_measurable W hf).div hf

theorem LogSlice.ratio_ball (h : LogSlice f c C a A L) (hw : W.pair.Bounded K) (R : ℝ) :
    IntegrableOn (marginalRatio W f) (closedBall (0 : Velocity) R) := by
  refine (integrableOn_const (C := collisionBound C a K / gaussianFloor c A R)
    measure_closedBall_lt_top.ne).mono'
    (measurable_marginalRatio W h.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
  rw [Real.norm_of_nonneg (marginalRatio_nonneg W h.density v)]
  exact h.local_ratio hw (mem_closedBall_zero_iff.mp hv)

theorem LogSlice.quotient_column (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) (w : Velocity) :
    Expected volume (fun v => gainQuotient (largeCut b γ ε) f R (v,w))
      (localGainFactor γ L * R^3 * ((closedBall (0 : Velocity) R).indicator
        (marginalRatio (largeRate b γ) f) w)) := by
  let W := largeCut b γ ε
  let U := closedBall (0 : Velocity) R
  let G (v : Velocity) := U.indicator (fun w => averagedGain W f (w,v) / f w) w
  have hm : Expected volume G (U.indicator (marginalRatio (largeRate b γ) f) w) := by
    by_cases hw : w ∈ U
    · simp only [G,indicator_of_mem hw]
      refine ⟨(h.gain_row (largeCut_bounded hb hγ ε) w).div_const _,?_⟩
      rw [integral_div]
      exact ratio_of_part h (largeRate_bounded hb hγ) (largeCut_le b γ ε) w
    simp only [G,indicator_of_notMem hw]
    exact ⟨integrable_zero _ _ _,by simp⟩
  have hk := localGainFactor_pos γ L
  have hr := one_pos.trans_le hR
  refine (hm.scale (by positivity : 0 ≤ localGainFactor γ L * R^3)).mono
    ((measurable_gainQuotient W h.continuous.measurable R).comp
      (measurable_id.prodMk measurable_const)) (fun _ => gainQuotient_nonneg W h.density _ _) ?_
  exact fun v => h.quotient_le hγ hb hR ε v w

end FengWangKac.Boltzmann
