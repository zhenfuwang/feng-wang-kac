import FengWangKac.BoltzmannTiltTrialScale
import FengWangKac.BoltzmannTiltClippedError

/-! # Constructing the time-independent likelihood for each large population -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def rawPair (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  updated (retained b γ) (rateClock b) f

def trialPair (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (B a : ℝ) (n : ℕ) :=
  roundPair f (core (rawPair b γ f) B (logRadius a n)) (blurScale n)

theorem trial_construction (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (ha : 0 < a₀) (hC : partnerEnvelope C a ≤ C₀)
    (hc : TestBound kernelPair C₁)
    (h : TrialCosts n (coreConstant c C A L) (updateLog c C A) C₁ (logRadius a₀ n)) :
    let D := updateLog c C A
    let K := coreConstant c C A L
    let R := logRadius a₀ n
    let Q := trialPair b₀ γ f D a₀ n
    Trial n b₀ γ f Q a₀ C₀ a (rateClock b₀) (4*D) K (exp 1) ∧
      (∫ x, |rowDensity f Q x - rowDensity f (rawPair b₀ γ f) x|) ≤
        pairBudget C a R (K*R) (blurScale n) := by
  intro D K R Q
  have hw := retained_clock hb hγ
  have ht := slice_test hf
  have hh := h.large.one
  have hr : 1 ≤ R := logRadius_one ha hh
  have hd := blurScale_range hh
  have hD : 1 ≤ D := updateLog_one _ _ hf.bounds.exponent
  have hk : 0 < K := coreConstant_pos _ _ hf.bounds.exponent hf.logControl.nonneg
  have hs := spatial_core hb hγ hf hr
  have hj : Rounded f (core (updated (retained b₀ γ) (rateClock b₀) f) D R) Q
      (K*R) (blurScale n) := rounded_core hw hf.density ht hs hD hd.1.le
  have hu := update_upper hw hf
  refine ⟨⟨hj.controlled hD hr hk h.close hu,fun v => ?_,?_,?_⟩,?_⟩
  · exact (hj.partner_bound hw hf h.close hD v).trans
      (mul_le_mul_of_nonneg_right hC (exp_pos _).le)
  · exact ⟨_,h.motion hc.nonneg,trial_motion hf.density hs (core_floor _ _ _) hc hd⟩
  · have hp := hj.approximate hw ht hD hr h.close hu
    exact ⟨_,_,h.error,h.cap,cut_control hb hγ hp hd.1⟩
  exact (row_contraction hf.density (pairDensity_integrable hf.density hj.law.test)
    (update_mass hw hf.density ht).1).trans (hj.distance hw hf hd.1.le)

theorem capBudget_nonneg (C a : ℝ) : 0 ≤ capBudget C a :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ => (exp_pos _).le))

theorem eventual_trial (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (ha : 0 < a₀) (hr : a₀ ≤ 2*a)
    (hC : partnerEnvelope C a ≤ C₀) :
    ∀ᶠ n in atTop,
      let D := updateLog c C A
      let K := coreConstant c C A L
      let Q := trialPair b₀ γ f D a₀ n
      Trial n b₀ γ f Q a₀ C₀ a (rateClock b₀) (4*D) K (exp 1) ∧
        (∫ x, |rowDensity f Q x - rowDensity f (rawPair b₀ γ f) x|) ≤ scalePow n (-187) := by
  obtain ⟨J,hJ⟩ := kernel_test
  have hk := coreConstant_pos c C hf.bounds.exponent hf.logControl.nonneg
  have hd := updateLog_one c C hf.bounds.exponent
  filter_upwards [trial_costs ha hk.le hd hJ.nonneg,
    power_constant (capBudget_nonneg C a)] with n h he
  obtain ⟨hu,hh⟩ := trial_construction hb hγ hf ha hC hJ h
  exact ⟨hu,hh.trans (h.distance ha hr he).le⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
