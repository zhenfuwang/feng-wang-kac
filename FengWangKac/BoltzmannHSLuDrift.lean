import FengWangKac.BoltzmannHSLuBound

/-! # Time modulus for arbitrary bounded observables with controlled squared jumps -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

theorem bounded_rate (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W₀.pair.Bounded K)
    (hΦ : Test X₁ M) (hR : ∀ V, carreMean W₀ X₁ V ≤ R)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    let X := hf.datum.boundedFlow hn hw
    |(n:ℝ)⁻¹ * (expectation (X t) X₁ - expectation (X s) X₁)| ≤
      2 * √(cost f * ((t-s)*R)) := by
  intro X
  have hm := hΦ.measurable.aestronglyMeasurable (μ := volume)
  have hb (V) : ‖X₁ V‖ ≤ M := hΦ.bound V
  have hi := hf.datum.master_time hn hw hw hs hm hb
  have hj := hf.datum.master_time hn hw hw (hs.trans ht) hm hb
  have hk := hi.symm.trans hj
  obtain ⟨hl,hu⟩ := integral_cost hf hn hw hs ht
  unfold X at *
  rw [hf.datum.bounded_evolution hn hw hΦ.measurable hb hs,
    hf.datum.bounded_evolution hn hw hΦ.measurable hb (hs.trans ht),
    add_sub_add_left_eq_sub,← intervalIntegral.integral_add_adjacent_intervals hi hk,
    add_sub_cancel_left]
  apply drift_optimization
  intro x
  have hc : IntervalIntegrable (fun _ => x^2 * R) volume s t := intervalIntegrable_const
  have hq := intervalIntegral.integral_mono_on ht ((hk.const_mul (n:ℝ)⁻¹).const_mul x)
    (hl.add hc)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine (hq ?_).trans ?_
  · intro r hr
    have hx := hf.datum.bounded_law hn hw (hs.trans hr.1)
    have h := (hf.barriers hn hw (hs.trans hr.1)).subrate_drift
      hf.bounds hx.integrable hn hw hw (fun _ => le_rfl) hm hb x
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    have hz := (carre_pairing hw hx.integrable hm hb).1
    refine (integral_mono_ae hz (hx.integrable.mul_const R) ?_).trans_eq ?_
    · filter_upwards [hx.bounds] with V hv
      exact mul_le_mul_of_nonneg_left (hR V) hv.1
    rw [integral_mul_const,hx.mass,one_mul]
  rw [intervalIntegral.integral_add hl hc,intervalIntegral.integral_const,smul_eq_mul]
  exact add_le_add hu (le_of_eq (by ring))

theorem full_rate (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : VerySoft γ) (hΦ : Test X₁ M)
    (hR : ∀ (W : Rate), (∀ z, W z ≤ full b γ z) → ∀ V, carreMean W X₁ V ≤ R)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    let X := particles hf hb hγ n
    |(n:ℝ)⁻¹ * (expectation (X t) X₁ - expectation (X s) X₁)| ≤
      2 * √(cost f * ((t-s)*R)) := by
  simp only [particles,dif_pos hn]
  have h r hr := hf.datum.expectation_limit hn hb hγ.nonpos (t := r) hr hΦ.measurable
    (show ∀ V, ‖X₁ V‖ ≤ M from hΦ.bound)
  refine le_of_tendsto (((h t (hs.trans ht)).sub (h s hs)).const_mul _).abs ?_
  filter_upwards with ε
  have hw := cutoff_frequency hb hγ.nonpos (radius ε).property.1 (radius ε).property.2
  exact bounded_rate hf hn hw hΦ (hR _ (cutoff_le _ _ _)) hs ht

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
