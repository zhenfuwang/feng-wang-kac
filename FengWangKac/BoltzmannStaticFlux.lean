import FengWangKac.BoltzmannStaticHits

/-! # Disintegration of the logarithmic flux for the two-hit density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem TiltLaw.log_row (h : TiltLaw K H f n) (hf : PositiveDensity f)
    (hw : W.pair.Bounded L) (hij : i ≠ j) :
    Integrable (fun V => chargeRow W K H i j V * tensorDensity f V) ∧
    mass K H f n * logPair W (density K H f) (tensorDensity f) i j =
      ∫ V, chargeRow W K H i j V * tensorDensity f V := by
  let J := W.particle hij
  let Φ := J.logFlux (density K H f) (tensorDensity f)
  have hi : Integrable Φ J.law := ((h.finite hw i).pair i j hij).logarithm
  have he (V : Configuration n) :
      mass K H f n * (∫ σ, J.rate (V,σ) * Φ (V,σ) ∂surface) =
        chargeRow W K H i j V * tensorDensity f V := by
    rw [chargeRow,← integral_const_mul,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change mass K H f n * (W (extract i j V,σ) * (W.particle hij).logFlux _ _ (V,σ)) = _
    rw [mul_left_comm,scaled_flux h hf]
    ring
  constructor
  · exact ((J.law_integrable.mp hi).integral_prod_left.const_mul (mass K H f n)).congr
      (ae_of_all _ he)
  rw [logPair_eq W _ _ hij,J.disintegrate hi,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ he)

theorem event_integral (hf : PositiveDensity f) (hs : MeasurableSet S) (c : ℝ) :
    Integrable (fun V => S.indicator (fun _ => c) V * tensorDensity f V) ∧
    (∫ V, S.indicator (fun _ => c) V * tensorDensity f V) =
      (law (velocityLaw f) n).real S * c := by
  have hi := (tensorDensity_integrable (N := n) hf.integrable).const_mul c
  constructor
  · simp only [← indicator_mul_left]
    exact hi.indicator hs
  rw [← base_integral hf (S.indicator (fun _ => c)),integral_indicator hs,
    setIntegral_const,smul_eq_mul]

theorem TiltLaw.log_events (h : TiltLaw K H f n) (hf : PositiveDensity f)
    (hw : W.pair.Bounded L) (hh : MeasurableSet H) (hp : MeasurableSet P)
    (hq : MeasurableSet Q) (hr : Remote H E) (hs : Matching.Symmetric E)
    (hc : Creates W H P Q E R a) (hij : i ≠ j) :
    (law (velocityLaw f) n).real (inputs K H P Q i j) * (a * log 2) -
      (law (velocityLaw f) n).real (two H n) * (L * (2 * log 2)) ≤
      mass K H f n * logPair W (density K H f) (tensorDensity f) i j := by
  obtain ⟨hi,he⟩ := h.log_row hf hw hij
  obtain ⟨hi₁,he₁⟩ := event_integral hf (inputs_meas K hh hp hq i j) (a*log 2)
  obtain ⟨hi₂,he₂⟩ := event_integral hf (two_meas hh n) (L*(2*log 2))
  rw [he,← he₁,← he₂,← integral_sub hi₁ hi₂]
  refine integral_mono (hi₁.sub' hi₂) hi ?_
  intro V
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_right (chargeRow_lower hw hh hr hs hc hij K V)
    (tensorDensity_pos hf.pos V).le

end Packets.Static

end FengWangKac.Boltzmann
