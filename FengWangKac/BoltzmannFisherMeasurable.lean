import FengWangKac.BoltzmannFisherResponse

/-! # Measurability of the transported derivative and its scalar tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

theorem inner_meas {v w : ι → Velocity} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun z => ⟪v z,w z⟫_ℝ) :=
  ((continuous_fst.inner (𝕜 := ℝ) continuous_snd) :
    Continuous (fun p : Pair => ⟪p.1,p.2⟫_ℝ)).measurable.comp (hv.prodMk hw)

theorem measurable_carry {e d : ι → Direction} {v : ι → Velocity}
    (he : Measurable e) (hd : Measurable d) (hv : Measurable v) :
    Measurable (fun z => carry (e z) (d z) (v z)) := by
  have hx := measurable_subtype_coe.comp he
  have hy := measurable_subtype_coe.comp hd
  exact (((inner_meas hx hy).smul hv).add
    ((inner_meas hv hx).smul hy)).sub ((inner_meas hv hy).smul hx)

theorem mass_measurable (hf : Continuous f) : Measurable (product f f) :=
  (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)

theorem massChange_measurable (hf : Continuous f) : Measurable (massChange f) :=
  ((mass_measurable hf).comp continuous_outgoing.measurable).sub
    ((mass_measurable hf).comp measurable_fst)

theorem response_measurable (hf : Datum f C a L) (γ : ℝ) :
    Measurable (fun x : Event => response γ f (before x) (after x)) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hb : Measurable before := measurable_fst
  have hp := mass_measurable hf.smooth.continuous
  have hm := measurable_score hf
  have hx := hm.comp ha.fst
  have hy := hm.comp ha.snd
  have h₁ := measurable_incoming.comp hb
  have h₂ := measurable_incoming.comp ha
  have h₃ := (hx.add hy).add (measurable_carry h₂ h₁ (hx.sub hy))
  exact ((((hp.comp ha).div_const 2).smul h₃).sub ((hp.comp hb).smul (hm.comp hb.fst))).add
    (((measurable_const.div (continuous_speed.measurable.comp hb)).mul
      (massChange_measurable hf.smooth.continuous)).smul (measurable_subtype_coe.comp h₁))

def testing (γ : ℝ) (f : Velocity → ℝ) (φ : Velocity → Velocity) (ψ : Velocity → ℝ)
    (x : Event) := ⟪response γ f (before x) (after x),φ x.1.1⟫_ℝ + massChange f x * ψ x.1.1

theorem testing_measurable (hf : Datum f C a L) (γ : ℝ) (hp : Measurable φ) (hq : Measurable ψ) :
    Measurable (testing γ f φ ψ) :=
  (inner_meas (response_measurable hf γ) (hp.comp measurable_fst.fst)).add
    ((massChange_measurable hf.smooth.continuous).mul (hq.comp measurable_fst.fst))

end Fisher

end FengWangKac.Boltzmann
