import FengWangKac.BoltzmannTiltForwardDistance

/-! # Reducing the one-particle comparison to a retained Euler step -/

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

def ForwardControl (W : Rate) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) (duration n T),
    ReferenceError (forward W f t) (u t) (scalePow n (-770)) (scalePow n (-985))

theorem ReferenceError.increase (h : ReferenceError f g s d) (hh : d ≤ D) :
    ReferenceError f g s D := by
  obtain ⟨E,hi,he,hb⟩ := h
  exact ⟨E,hi,he.trans hh,hb⟩

theorem transfer_forward (hw : Clock W B) (ht : Test f) (hq : Law f Q) (hn : Large n)
    (hh : PowerBound n (2*B) 1) (hs : PowerBound n t (-800))
    (he : (∫ x, |rowDensity f Q x-rowDensity f (updated W B f) x|) ≤ scalePow n (-187))
    (hf : ReferenceError (forward W f t) g (scalePow n (-770)) (scalePow n (-985))) :
    ReferenceError (mixture f Q (speed n B*t)) g (scalePow n (-770)) (scalePow n (-979)) := by
  have hv := speed_bound hn.population hw.positive.le
  have hτ := (hh.lower hv.1 hv.2.1).mul hs
  have hτ' : speed n B*t ∈ Ico (0:ℝ) 1 :=
    ⟨hτ.nonneg,(hτ.at_most_half hn (by norm_num)).trans_lt (by norm_num)⟩
  have hx := (hq.mixture_density hτ').integrable.sub' (forward_integrable hw hq.density t)
  have hu := mixture_distance hw ht hq hn hh hs he
  refine (hf.perturb (scalePow_pos _ _).le hx hu).increase ?_
  have hb := ((power_one n).sum (power_self n (-770)) hn).mul (power_self n (-985))
  exact (((power_self n (-985)).sum hb hn).mono hn (by norm_num :
    1+max (-985:ℝ) (1+max 0 (-770) + -985) ≤ -979)).le

theorem approximations (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (ha : 0 < a₀) (hr : a₀ ≤ 2*a)
    (hC : partnerEnvelope C a ≤ C₀) (he : ForwardControl (retained b₀ γ) f u₀ T₀) :
    Approximations b₀ γ f u₀ T₀ a₀ C₀ a (rateClock b₀)
      (4*updateLog c C A) (coreConstant c C A L) (exp 1) := by
  have hw := retained_clock hb hγ
  filter_upwards [eventual_trial hb hγ hf ha hr hC,he,eventually_large,
    power_constant (mul_nonneg two_pos.le hw.positive.le)] with n hq hv hn hh
  obtain ⟨ht,hd⟩ := hq
  exact ⟨_,ht,fun t h => transfer_forward hw (slice_test hf) ht.law hn hh
    (hn.power_time (in_window h)) hd (hv t h)⟩

theorem cubic_of_forward (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hu : ShortReference u₀ T₀ c₁ A₁)
    (he : ForwardControl (retained b₀ γ) f u₀ T₀) :
    ∃ D > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      FiniteRate (fun t => hf.datum.solution hn hb.folded hγ.nonpos t) u₀ (duration n T₀)
        (D * shortFactor n) := by
  have ha := hf.bounds.decay
  have hk := (retained_clock hb hγ).positive
  have hp := updateLog_one c C hf.bounds.exponent
  have hr : 0 < min 1 (a/2) := lt_min one_pos (half_pos ha)
  have hd : min 1 (a/2) ≤ 2*a :=
    (min_le_right _ _).trans (by linarith only [ha])
  have ht := approximations hb hγ hf hr hd (le_max_right C (partnerEnvelope C a)) he
  exact criterion hγ hb hf hu (le_max_left _ _) hr (min_le_left _ _) (min_le_right _ _)
    hk.le (mul_nonneg (by norm_num) (zero_le_one.trans hp)) (exp_pos _).le ht

end Tilt

end Matching

end FengWangKac.Boltzmann
