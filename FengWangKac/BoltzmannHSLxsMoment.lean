import FengWangKac.BoltzmannHSLxrCombination
import FengWangKac.BoltzmannHSLwzDeFinetti

/-! # A common mean budget after static disintegration -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

/-- A fourth moment on one observed label suffices. -/
def Budget (U : ∀ k, ℝ → Configuration k → ℝ) (T M : ℝ) :=
  ∀ t ∈ Icc 0 T, Expected volume (fun V => quartic V * U 1 t V) M

theorem budget_of_limit (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (hi : Integrable (fun v => ‖v‖^4 * f v)) (T : ℝ) :
    Budget U T (growth b I (fourth f) T) := by
  intro t ht
  refine (hu.fourth_block hz hi 1 ht.1).trans ?_
  simpa using (growth_mono (b := b) (I := I) (K := fourth f) ht.1 ht.2)

theorem quartic_exchange (μ₁ : DeFinetti A₁ I)
    (he : Expected volume (fun V => quartic V * A₁ 1 V) M) :
    Expected μ₁.μ (fun ω => ∫ v, ‖v‖^4 * μ₁.f ω v) M ∧
      ∀ᵐ ω ∂μ₁.μ, Integrable (fun v => ‖v‖^4 * μ₁.f ω v) := by
  have hm : Measurable (quartic (n := 1)) := by unfold quartic; fun_prop
  obtain ⟨hi,hv⟩ := Comparison.exchange μ₁ hm he.integrable
  have hh := (exchange_joint μ₁ hm he.integrable).prod_right_ae
  let e := MeasurableEquiv.funUnique (Fin 1) Velocity
  have hp : MeasurePreserving e volume volume := measurePreserving_funUnique _ _
  have hq (ω : Sample) : expect (tensorDensity (N := 1) (μ₁.f ω)) quartic =
      ∫ v, ‖v‖^4 * μ₁.f ω v := by
    rw [← hp.integral_comp',expect]
    simp only [quartic,tensorDensity,Fin.sum_univ_one,Fin.prod_univ_one]
    rfl
  simp_rw [hq] at hi hv
  refine ⟨⟨hi,hv.ge.trans he.le⟩,?_⟩
  filter_upwards [hh] with ω hω
  refine (hp.integrable_comp_emb e.measurableEmbedding).mp ?_
  simp only [quartic,tensorDensity,Fin.sum_univ_one,Fin.prod_univ_one] at hω
  exact hω

theorem bracket_expect (hf : Density f) (hi : Integrable (fun v => ‖v‖^4*f v)) :
    Expected volume (fun v => bracket v ^ (2+(2:ℝ)) * f v)
      (2*(1+∫ v, ‖v‖^4*f v)) := by
  have h₁ : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have h₂ : Expected volume (fun v => ‖v‖^4*f v) (∫ v, ‖v‖^4*f v) := ⟨hi,le_rfl⟩
  have hm := hf.measurable
  refine ((h₁.add h₂).scale zero_le_two).mono (by unfold bracket; fun_prop)
    (fun v => mul_nonneg (rpow_nonneg (bracket_pos _).le _) (hf.nonneg _)) (fun v => ?_)
  have hp : bracket v ^ (2+(2:ℝ)) ≤ 2*(1+‖v‖^4) := by
    rw [show 2+(2:ℝ) = ↑(2+2:ℕ) by norm_num,rpow_natCast,pow_add,bracket_sq]
    nlinarith [sq_nonneg (‖v‖^2 - 1)]
  exact (mul_le_mul_of_nonneg_right hp (hf.nonneg v)).trans_eq (by ring)

end Transport
end FengWangKac.Boltzmann
