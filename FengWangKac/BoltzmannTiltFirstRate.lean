import FengWangKac.BoltzmannTiltFirstOrder

/-! # Cubic entropy from a Gaussian lower bound and the initial Taylor estimate -/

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

theorem QuadraticStart.forward_control (he : QuadraticStart b₀ γ f u₀ T₀ M)
    (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hu : ShortReference u₀ T₀ c₁ A₁) :
    ForwardControl (retained b₀ γ) f u₀ T₀ := by
  have ha := hf.bounds.decay
  have hc := hf.bounds.upper_pos.le
  have hl := hf.logControl.nonneg
  filter_upwards [eventually_large,power_constant (rateClock_pos b₀).le,
    power_constant (fluxPrice_nonneg b₀ hl C ha),power_constant (weightMass_nonneg (a/8)),
    projection_subpower b₀ hl hc (half_pos ha) 1 one_pos,
    power_constant he.nonneg] with n hn hB hp hw hr hM
  intro t ht
  have hv := hn.power_time (in_window ht)
  refine first_reference hb hγ hf hu he (in_time ht)
    ((hB.mul hv).at_most_half hn (by norm_num)) (logRadius (a/2) n) ?_ ?_
  · exact (((hn.two.mul hr).mul hv).mono hn (by norm_num : (1:ℝ)+1+ -800 ≤ -770)).le
  have htail := (hv.mul (hp.mul (power_far hn ha))).mul hw
  exact (((hM.mul hv.square).sum htail hn).mono hn (by norm_num)).le

theorem QuadraticStart.cubic_rate (he : QuadraticStart b₀ γ f u₀ T₀ M)
    (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hu : ShortReference u₀ T₀ c₁ A₁) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hf.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b₀ γ f C a (fun t => X t) ∧
      FiniteRate X u₀ (min T₀ ((n:ℝ)^((-5:ℝ)/6))) (K*(1+log (n:ℝ))^3/n) := by
  obtain ⟨K,hK,hs⟩ := cubic_of_forward hb hγ hf hu (he.forward_control hb hγ hf hu)
  refine ⟨K,hK,fun {n} hn => ⟨hf.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos,?_⟩⟩
  rw [div_eq_mul_inv _ (n:ℝ),mul_assoc]
  exact hs hn

theorem eventually_duration (ht : 0 < T₀) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^((-5:ℝ)/6) ≤ T₀ := by
  filter_upwards [eventually_large,scalePow_eventually (by norm_num : (0:ℝ) < 800) T₀⁻¹]
    with n hn he
  have hh := one_div_le_one_div_of_le (inv_pos.mpr ht) he
  rw [one_div,one_div,inv_inv,scalePow_inv,scalePow_time hn.one] at hh
  exact hh

end Tilt

end Matching

end FengWangKac.Boltzmann
