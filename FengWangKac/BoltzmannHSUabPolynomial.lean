import FengWangKac.BoltzmannHSUabWeight

/-! # Moment bounds for the static part of a logarithmic jump -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z q a₁ a₂ a₃ a₄ P E U₀ : ℝ}

def degree (m : ℕ) := 2 * (m+1)

def polynomial (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  f v ^ 3 + 2^degree m * Relaxation.weight (2*degree m) f v

def travel (m : ℕ) (f g : Velocity → ℝ) (p : Pair) :=
  leg (fun v => g v ^ 2) f p + (leg (polynomial m f) f p + leg (polynomial m f) f p.swap)

def travelCost (m : ℕ) (B M : ℝ) := 1 + 2 * (B + 2^degree m * M)

theorem weight_meas (hf : LogSlice f c C a A L) (m : ℕ) :
    Measurable (Relaxation.weight m f) :=
  ((show Continuous bracket by unfold bracket; fun_prop).measurable.pow_const m).mul hf.continuous.measurable

theorem polynomial_meas (hf : LogSlice f c C a A L) (m : ℕ) :
    Measurable (polynomial m f) :=
  (hf.continuous.measurable.pow_const 3).add (measurable_const.mul (weight_meas hf _))

theorem polynomial_nonneg (hf : PositiveDensity f) (m : ℕ) (v : Velocity) :
    0 ≤ polynomial m f v := add_nonneg (pow_nonneg (hf.pos v).le 3)
      (mul_nonneg (by positivity) (Relaxation.weight_nonneg hf _ _))

theorem polynomial_control (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hM : Relaxation.moment (2*degree m) f ≤ M) :
    Fisher.Temporal.Dual.Control (polynomial m f) (B + 2^degree m * M) := by
  have he : Expected volume (Relaxation.weight (2*degree m) f) M :=
    ⟨Relaxation.weight_int hf (by unfold degree; positivity),hM⟩
  exact ⟨polynomial_meas hf m,polynomial_nonneg hf.density m,
    hB.add (he.scale (by positivity))⟩

theorem travel_meas (hf : LogSlice f c C a A L) (hg : Measurable g) (m : ℕ) :
    Measurable (travel m f g) := by
  have hl := leg_measurable (polynomial_meas hf m) hf.continuous.measurable
  exact (leg_measurable (hg.pow_const 2) hf.continuous.measurable).add
    (hl.add (hl.comp measurable_swap))

theorem travel_nonneg (hf : PositiveDensity f) (m : ℕ) (g : Velocity → ℝ) (p : Pair) :
    0 ≤ travel m f g p := by
  have hl := leg_nonneg (polynomial_nonneg hf m) hf
  exact add_nonneg (leg_nonneg (fun _ => sq_nonneg _) hf _) (add_nonneg (hl _) (hl _))

theorem travel_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hM : Relaxation.moment (2*degree m) f ≤ M)
    (hg : Measurable g) (hG : Expected volume (fun v => g v^2) 1) :
    Expected (radialPairs γ) (travel m f g) (Temporal.kernel γ B * travelCost m B M) := by
  have hl : Fisher.Temporal.Dual.Control (fun v => g v ^ 2) 1 :=
    ⟨hg.pow_const _,fun _ => sq_nonneg _,hG⟩
  have h₁ := leg_expected hf hγ hB hl
  have h₂ := leg_expected hf hγ hB (polynomial_control hf hB hM)
  rw [radial_expected,Measure.volume_eq_prod] at h₁ h₂ ⊢
  have hv := h₁.add (h₂.add (Temporal.reverse h₂))
  simp only [travel,mul_add]
  simp only [speed_swap] at hv
  exact hv.trans (by unfold travelCost; linarith)

theorem scale_travel (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hm : -2 - γ < power m)
    (hB : Expected volume (fun v => f v^3) B) (hM : Relaxation.moment (2*degree m) f ≤ M)
    (hg : Measurable g) (hG : Expected volume (fun v => g v^2) 1) :
    Expected ((spinLaw κ).prod volume)
      (fun z => |z.1.1| ^ (power m - 1) * travel m f g (orbit 0 z))
      (scaleCost γ B m * travelCost m B M) := by
  have hk := soft_scale hγ hm
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have h₁ := orbit_cost (scale_expected hκ
    (travel_meas hf hg m) (travel_nonneg hf.density _ _)
    (travel_expected hf hk hB hM hg hG) (travel_expected hf h₂ hB hM hg hG)) 0
  simp only [orbit_speed] at h₁
  exact h₁.trans (by unfold scaleCost; linarith)

theorem energy_power (p : Pair) (k : ℕ) :
    (1 + energy p) ^ k ≤ 2^k * (bracket p.1 ^ (2*k) + bracket p.2 ^ (2*k)) := by
  have ht : 0 ≤ 1 + energy p := by unfold energy; positivity
  rw [pow_mul,pow_mul,bracket_sq,bracket_sq]
  rcases le_total (‖p.1‖^2) (‖p.2‖^2) with h|h
  · have hs : 1 + energy p ≤ 2 * (1 + ‖p.2‖^2) := by unfold energy; linarith
    refine (pow_le_pow_left₀ ht hs k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hs : 1 + energy p ≤ 2 * (1 + ‖p.1‖^2) := by unfold energy; linarith
  refine (pow_le_pow_left₀ ht hs k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem rootPair_sq (hf : PositiveDensity f) (p : Pair) :
    rootPair f p ^ 2 = f p.1 * f p.2 := by
  rw [rootPair,mul_pow,root_sq hf,root_sq hf]

theorem travel_bound (hf : PositiveDensity f) (m : ℕ) (g : Velocity → ℝ) (p : Pair) :
    speed p * ((g p.1 * amplitude f p.2)^2 +
      ((1+energy p)^degree m * (rootPair f p)^2 + ((rootPair f p)^2)^2)) ≤
      travel m f g p := by
  have h := mul_nonneg (hf.pos p.1).le (hf.pos p.2).le
  have hp := mul_le_mul_of_nonneg_right (energy_power p (degree m)) h
  have hq := mul_le_mul_of_nonneg_right (sq_nonneg (f p.1-f p.2)) h
  simp only [travel,leg,polynomial,Relaxation.weight,speed_swap,Prod.fst_swap,Prod.snd_swap,
    mul_pow,root_sq hf]
  rw [rootPair_sq hf]
  have he (a b c : ℝ) : a*b*c = a*(b*c) := mul_assoc _ _ _
  simp only [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp,hq,sq_nonneg (f p.1 * f p.2)])
    (speed_nonneg _)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
