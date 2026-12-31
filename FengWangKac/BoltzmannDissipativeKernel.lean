import FengWangKac.BoltzmannDissipativeCharge

/-! # Integrability and cutoff error for reversible charges -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

def slow (g : Velocity → ℝ) (δ : ℝ) :=
  adjust g {e | speed (before e) ≤ δ}

theorem slow_charge (hg : PositiveDensity g) (hm : Measurable g) (δ : ℝ) :
    Charge g (slow g δ) := by
  refine adjust_charge hg hm
    (measurableSet_le (continuous_speed.measurable.comp measurable_fst)
      measurable_const) (fun e => ?_)
  change speed (reverse e).1 ≤ δ ↔ speed e.1 ≤ δ
  rw [reverse_speed]

def rateIntegral (W : Rate) (D₀ : Event → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * D₀ (p,σ) ∂surface

def coefficient (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ) (p : Pair) :=
  rateIntegral W D₀ p / product g g p

def adjusted (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ) (p : Pair) :=
  coefficient W D₀ g p - projection W g p.1 - projection W g p.2

namespace Charge

theorem int (hc : Charge g D₀) (hi : PairIntegrable W g) :
    Integrable (fun e => W e * D₀ e) events := by
  refine (weighted_int hi).norm.mono' (W.measurable.mul hc.measurable).aestronglyMeasurable
    (ae_of_all _ fun e => ?_)
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc.dominated e) (abs_nonneg _)

theorem projected (hc : Charge g D₀) (hi : PairIntegrable W g) :
    Integrable (rateIntegral W D₀) := (hc.int hi).integral_prod_left

theorem gap (hc : Charge g D₀) (hi : PairIntegrable W g) (hj : PairIntegrable W' g) :
    (∫ p, ‖rateIntegral W D₀ p - rateIntegral W' D₀ p‖) ≤ discrepancy W W' g := by
  have ha := hc.int hi
  have hb := hc.int hj
  refine (le_trans ?_ (Viscosity.projection_l1 (ha.sub hb))).trans ?_
  · refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [ha.prod_right_ae,hb.prod_right_ae] with p hp hp'
    simp only [rateIntegral,Pi.sub_apply]
    rw [integral_sub hp hp']
  refine integral_mono (ha.sub hb).norm ((weighted_int hi).sub (weighted_int hj)).norm
    (fun e => ?_)
  simp only [Pi.sub_apply,← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc.dominated e) (abs_nonneg _)

theorem tensor_int (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hp : PositiveDensity g) (hij : i ≠ j) :
    Integrable (fun V => rateIntegral W D₀ (extract i j V) * remaining g (separate hij V).2) := by
  have hh := (hc.projected hi).mul_prod (remaining_integrable i j hp.integrable)
  rw [← Measure.volume_eq_prod] at hh
  exact (separate_preserving hij).integrable_comp_of_integrable hh

theorem tensor_weight (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hp : PositiveDensity g) (hij : i ≠ j) :
    Integrable (fun Y : Attempt n =>
      D₀ (event i j Y) * remaining g (separate hij Y.1).2) (W.particle hij).law := by
  have hh := (splitEvent_preserving hij).integrable_comp_of_integrable
    ((hc.int hi).mul_prod (remaining_integrable i j hp.integrable))
  refine (W.particle hij).law_integrable.mpr (hh.congr ?_)
  filter_upwards with Y
  simp only [Function.comp_apply,splitEvent_apply,mul_assoc]
  rfl

end Charge

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
