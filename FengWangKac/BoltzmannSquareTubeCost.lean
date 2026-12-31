import FengWangKac.BoltzmannSquareTubeCap

/-! # A lower bound on any envelope of the centered kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem radius_bound_of_flux {V : ℝ} (hγ : VerySoft γ) (hm : Measurable f)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) (hq : (∫ v, ‖Q (full b γ) f f v‖) ≤ V)
    (hp : PositiveDensity f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hg : LogSlice g c C a A L) (he : f =ᵐ[volume] g)
    (hr : 100 ≤ R) (hs : s ∈ Ioc (0:ℝ) 1) (hK : 0 < K)
    (hk : SquareAt (full b γ) f K)
    (hc : Concentration (velocityLaw f) R s B) :
    (∫ p in tube R 6, averagedGain (largeRate b γ) f p) ≤
      ((|B|+1)*s/R^3)*K + (2*V*B + cap b γ L*B^2)*s := by
  haveI := (plain hp).probability
  have hr' : 0 < R := by linarith
  have hs' := hs.1
  have hm₀ := hc.product hr (le_refl _)
  have hz : ((velocityLaw f).prod (velocityLaw f)).real (tube R 6) ≤
      ((|B|+1)*s/R^3)^2 := by
    rw [div_pow,mul_pow,← pow_mul]
    exact hc.product hr (by nlinarith [sq_abs B,abs_nonneg B])
  have hx := change_bound hb hγ hν hg he hp hi hr
  have hh := change_upper hp hm hi hK hk
    (by positivity : 0 < (|B|+1)*s/R^3) hq hr hz hc.total
  obtain ⟨hy,hcap⟩ := tax_cap (largeRate_bounded hb hγ)
    hg.logControl.nonneg (by linarith : 1 ≤ R)
  have hw := cap_term measureReal_nonneg hm₀ hr' hs hy hcap
  exact hx.trans ((add_le_add hh hw).trans_eq (by ring))

theorem radius_bound (hP : P.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hg : LogSlice g c C a A L) (he : u t =ᵐ[volume] g)
    (hr : 100 ≤ R) (hs : s ∈ Ioc (0:ℝ) 1) (hK : 0 < K)
    (hk : SquareAt (full b γ) (u t) K)
    (hc : Concentration (velocityLaw (u t)) R s B) :
    (∫ p in tube R 6, averagedGain (largeRate b γ) (u t) p) ≤
      ((|B|+1)*s/R^3)*K + (2*fluxPrice b γ f*B + cap b γ L*B^2)*s := by
  have hq := hP.flux_l1 ht
  rw [Viscosity.flux_eq] at hq
  exact radius_bound_of_flux P.soft (hP.density t ht).measurable
    (hP.difference_integrable ht) hq hp hb hν hg he hr hs hK hk hc

theorem price (hB : 0 < B) (hr : 0 < R) (hs : 0 < s) (ht : 0 < t)
    (he : C*t ≤ a/2) (hu : a*s ≤ B*(t*s)/R^3*K + C*(t*s)) :
    a/(2*B)*R^3/t ≤ K := by
  have hz : a/2*s ≤ B*(t*s)/R^3*K := by linarith only [hu,mul_le_mul_of_nonneg_right he hs.le]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hz
  rw [div_mul_eq_mul_div,div_right_comm,div_le_iff₀ (by positivity),div_le_iff₀ ht]
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hz]

theorem early_price (ha : 0 < a) (C : ℝ) :
    ∀ᶠ R in atTop, ∀ t ∈ Packets.window R, C*t ≤ a/2 := by
  filter_upwards [polynomial_absorb 0 |C| (by norm_num : (0:ℝ) < 12) (half_pos ha)]
    with R hR t ht
  rw [pow_zero,mul_one] at hR
  exact (mul_le_mul (le_abs_self C) ht.2 (time_bounds ht).1.le (abs_nonneg _)).trans hR

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
