import FengWangKac.BoltzmannShortBalance

/-! # Uniform short-time moment and entropy bounds under energy conditioning -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

namespace SectorLaw

theorem moment_gronwall (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ) (hb : b.Folded)
    (hd : ∀ z, W z ≤ full b γ z) (hf : LogSlice f c C a A L) (ht : 0 ≤ t) :
    momentAverage γ ((particleForm hn hw).flow t x) ≤
      (momentAverage γ x + 2*normalizedEntropy x (tensorDensity f)) *
        exp (shortExponent L b.betaTwo * t) := by
  let X := fun r => (particleForm hn hw).flow r x
  let M := shortExponent L b.betaTwo
  let Y := fun r => momentAverage γ (X r)
  have hi : IntervalIntegrable Y volume 0 t := hx.test_time hs hn hw (moment_test hs hγ) ht
  refine integral_gronwall (y := Y) ht (shortExponent_nonneg L b.second_pos.le)
    (hi.const_mul M) ?_ ?_ (ae_of_all _ fun _ => le_rfl)
  · exact fun _ h => momentAverage_nonneg γ (hx.flow hs hn hw h.1).nonneg
  intro r hr
  rw [intervalIntegral.integral_const_mul]
  exact (hx.short_balance hs hn hw hγ hb hd hf hr.1).2

theorem short_entropy (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ) (hb : b.Folded)
    (hd : ∀ z, W z ≤ full b γ z) (hf : LogSlice f c C a A L) (ht : t ∈ Icc 0 1) :
    let X := fun r => (particleForm hn hw).flow r x
    let H := normalizedEntropy x (tensorDensity f)
    let M := momentAverage γ x
    normalizedEntropy (X t) (tensorDensity f) + (∫ r in (0:ℝ)..t, entropyLoss W (X r)) ≤
      2*H + 4*(36*L^2*b.betaTwo)*(M+2*H)*exp (shortExponent L b.betaTwo)*t := by
  intro X H M
  have hh : 0 ≤ H := (hx.entropy hs hf.density hf.bounds).entropy_nonneg
  have hp : 0 ≤ M := momentAverage_nonneg γ hx.nonneg
  have hu := shortExponent_nonneg L b.second_pos.le
  have hi : IntervalIntegrable (fun r => momentAverage γ (X r)) volume 0 t :=
    hx.test_time hs hn hw (moment_test hs hγ) ht.1
  have he : (∫ r in (0:ℝ)..t, momentAverage γ (X r)) ≤
      (M+2*H)*exp (shortExponent L b.betaTwo)*t := by
    refine le_trans (b := ∫ _ in (0:ℝ)..t, (M+2*H)*exp (shortExponent L b.betaTwo))
      (intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const ?_) ?_
    · intro r hr
      refine (hx.moment_gronwall hs hn hw hγ hb hd hf hr.1).trans ?_
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ M+2*H by positivity)
      exact exp_le_exp.mpr (mul_le_of_le_one_right hu (hr.2.trans ht.2))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  have hv : 0 ≤ normalizedEntropy (X t) (tensorDensity f) :=
    ((hx.flow hs hn hw ht.1).entropy hs hf.density hf.bounds).entropy_nonneg
  have h₀ := (hx.short_balance hs hn hw hγ hb hd hf ht.1).1
  have hz := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4*(36*L^2*b.betaTwo) by have := b.second_pos; positivity)
  unfold X H M at *
  linarith only [h₀,hv,hz]

end SectorLaw

end FengWangKac.Boltzmann
