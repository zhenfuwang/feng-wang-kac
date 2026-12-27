import FengWangKac.BoltzmannOutwardBall

/-! # The truncated square quotient with the full gain marginal -/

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

def gainQuotient (W : Rate) (f : Velocity → ℝ) (R : ℝ) (p : Pair) :=
  if energy p ≤ R^2 then
    averagedGain W f p ^ 2 / (gainMarginal W f p.1 * f p.2)
  else 0

def gainInformation (W : Rate) (f : Velocity → ℝ) (R : ℝ) :=
  ∫ p, gainQuotient W f R p

theorem gainQuotient_nonneg (W : Rate) (hf : PositiveDensity f) (R : ℝ) (p : Pair) :
    0 ≤ gainQuotient W f R p := by
  unfold gainQuotient
  split
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (gainMarginal_nonneg _ hf _) (hf.pos _).le)
  exact le_rfl

theorem gainInformation_nonneg (W : Rate) (hf : PositiveDensity f) (R : ℝ) :
    0 ≤ gainInformation W f R := integral_nonneg (gainQuotient_nonneg _ hf _)

theorem measurable_time_quotient (W : Rate) (hu : Measurable (Function.uncurry u)) (R : ℝ) :
    Measurable (fun z : ℝ × Pair => gainQuotient W (u z.1) R z.2) := by
  have hm := (measurable_time_marginal W hu).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun z : ℝ × Pair => (z.1,z.2.1)))
  have hf := hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
    Measurable (fun z : ℝ × Pair => (z.1,z.2.2)))
  exact Measurable.ite (measurableSet_le (continuous_energy.measurable.comp measurable_snd)
    measurable_const) (((measurable_time_gain W hu).pow_const 2).div (hm.mul hf)) measurable_const

theorem measurable_gainQuotient (W : Rate) (hf : Measurable f) (R : ℝ) :
    Measurable (gainQuotient W f R) :=
  Measurable.ite (measurableSet_le continuous_energy.measurable measurable_const)
    (((measurable_averagedGain hf W).pow_const 2).div
      (((gainMarginal_measurable _ hf).comp measurable_fst).mul (hf.comp measurable_snd)))
    measurable_const

private theorem quotient_scale {x y k z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (hk : 0 ≤ k) (he : x ≤ k * y) : x^2 / (y*z) ≤ k * (x / z) := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,zero_mul,div_zero]
    positivity
  rw [div_le_iff₀ (mul_pos h hz),sq]
  refine (mul_le_mul_of_nonneg_left he hx).trans_eq ?_
  field_simp

theorem LogSlice.quotient_le (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) (v w : Velocity) :
    gainQuotient (largeCut b γ ε) f R (v,w) ≤
      localGainFactor γ L * R^3 * ((closedBall (0 : Velocity) R).indicator
        (fun w => averagedGain (largeCut b γ ε) f (w,v) / f w) w) := by
  have hr := one_pos.trans_le hR
  let W := largeCut b γ ε
  have hK := localGainFactor_pos γ L
  have hw := h.density.pos w
  have ha := averagedGain_nonneg W h.density (v,w)
  unfold gainQuotient
  split_ifs with he
  · rw [indicator_of_mem (show w ∈ closedBall (0 : Velocity) R from
      mem_closedBall_zero_iff.mpr (energy_components hr.le he).2)]
    rw [show (w,v) = (v,w).swap by rfl,averagedGain_swap]
    exact quotient_scale ha (gainMarginal_nonneg W h.density v) hw
      (mul_nonneg hK.le (pow_nonneg hr.le _)) (h.local_gain hγ hb hR he ε)
  refine mul_nonneg (by positivity) (indicator_nonneg ?_ _)
  exact fun w _ => div_nonneg (averagedGain_nonneg _ h.density _) (h.density.pos _).le

end FengWangKac.Boltzmann
