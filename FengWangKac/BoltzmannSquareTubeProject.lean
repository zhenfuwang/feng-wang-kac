import FengWangKac.BoltzmannSquareTubeChange
import FengWangKac.BoltzmannSquareTubeMean

/-! # Bounding both one-particle projections on an outgoing tube -/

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

theorem test_product (hf : Integrable f) (hg : Integrable g)
    (hf' : ∀ v, 0 ≤ f v) (hg' : ∀ v, 0 ≤ g v) (hr : 100 ≤ R) :
    (∫ p in tube R 6, product f g p) ≤
      (∫ v in zone R, f v) * (∫ v in zone R, g v) := by
  have hs : tube R 6 ⊆ zone R ×ˢ zone R := by
    rintro ⟨v,w⟩ h
    exact ⟨tube_zone hr h,tube_zone hr (tube_symmetric R 6 v w h)⟩
  have hi : Integrable (product f g) := hf.mul_prod hg
  refine (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun p => mul_nonneg (hf' p.1) (hg' p.2)) (Eventually.of_forall hs)).trans_eq ?_
  exact setIntegral_prod_mul f g _ _

theorem charge (hf : PositiveDensity f) (hg : Integrable g) (hB : (∫ v, ‖g v‖) ≤ B)
    (hr : 100 ≤ R) (hc : (velocityLaw f).real (zone R) ≤ A) :
    (∫ p in tube R 6, product g f p) ≤ B*A ∧
    (∫ p in tube R 6, product f g p) ≤ B*A := by
  have hu : (∫ v in zone R, f v) ≤ A := by
    rwa [law_mass hf.integrable (plain hf).nonneg (zone_meas R)] at hc
  have hn : 0 ≤ B := (integral_nonneg fun v => norm_nonneg (g v)).trans hB
  have hk := (setIntegral_le_integral hg.norm (ae_of_all _ fun v => norm_nonneg (g v))
    (s := zone R)).trans hB
  have hp : 0 ≤ ∫ v in zone R, f v := integral_nonneg (plain hf).nonneg
  constructor
  · refine le_trans ?_ ((test_product hg.norm hf.integrable (fun _ => norm_nonneg _)
      (plain hf).nonneg hr).trans (mul_le_mul hk hu hp hn))
    exact integral_mono (hg.mul_prod hf.integrable).integrableOn
      (hg.norm.mul_prod hf.integrable).integrableOn fun p =>
        mul_le_mul_of_nonneg_right (show g p.1 ≤ ‖g p.1‖ by rw [Real.norm_eq_abs]; exact le_abs_self _) (hf.pos p.2).le
  · rw [mul_comm B]
    refine le_trans ?_ ((test_product hf.integrable hg.norm (plain hf).nonneg
      (fun _ => norm_nonneg _) hr).trans (mul_le_mul hu hk
        (integral_nonneg fun _ => norm_nonneg _) (hp.trans hu)))
    exact integral_mono (hf.integrable.mul_prod hg).integrableOn
      (hf.integrable.mul_prod hg.norm).integrableOn fun p =>
        mul_le_mul_of_nonneg_left (show g p.2 ≤ ‖g p.2‖ by rw [Real.norm_eq_abs]; exact le_abs_self _) (hf.pos p.1).le

theorem decomposition (hf : PositiveDensity f) (W : Rate) (p : Pair) :
    product f f p * centered W f p =
      change W f p - product (Q W f f) f p - product f (Q W f f) p := by
  rw [centered,change_eq hf,product,product,product,← projection_product hf,
    ← projection_product hf]
  ring

theorem change_upper (hf : PositiveDensity f) (hm : Measurable f)
    (hi : Integrable (Viscosity.difference f) W.law)
    (hK : 0 < K) (hk : SquareAt W f K) (hA : 0 < A)
    (hB : (∫ v, ‖Q W f f v‖) ≤ B)
    (hr : 100 ≤ R) (hu : ((velocityLaw f).prod (velocityLaw f)).real (tube R 6) ≤ A^2)
    (hc : (velocityLaw f).real (zone R) ≤ M) :
    (∫ p in tube R 6, change W f p) ≤ A*K + 2*B*M := by
  have hg : Integrable (Q W f f) := by rw [collision_eq]; exact Regularized.nested_int hi
  have hi' : Integrable (change W f) := (rows hi).integral_prod_left
  have h₁ : Integrable (product (Q W f f) f) := hg.mul_prod hf.integrable
  have h₂ : Integrable (product f (Q W f f)) := hf.integrable.mul_prod hg
  have he := square_test hf hm hK hk hA (tube_open R 6).measurableSet hu
  simp_rw [decomposition hf] at he
  have h₀ : Integrable (fun p => change W f p - product (Q W f f) f p) := hi'.sub h₁
  rw [integral_sub h₀.integrableOn h₂.integrableOn,
      integral_sub hi'.integrableOn h₁.integrableOn] at he
  obtain ⟨hz,hz'⟩ := charge hf hg hB hr hc
  linarith only [he,hz,hz']

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
