import FengWangKac.BoltzmannBackwardTest

/-! # Local mass controls the weighted encounter frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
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
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

def average (f : Velocity → ℝ) (ξ : Velocity) (r : ℝ) := ∫ v, probe ξ r v * f v

def cost (γ δ B : ℝ) := radialCost ((γ+δ)/2-2) B

theorem cost_nonneg (hB : 0 ≤ B) (γ δ : ℝ) : 0 ≤ cost γ δ B :=
  add_nonneg (add_nonneg (integral_nonneg (localPower_nonneg _)) zero_le_one) hB

theorem average_int (hr : 0 < r) (hf : Integrable f) (ξ : Velocity) :
    Integrable (fun v => probe ξ r v * f v) :=
  hf.bdd_mul (probe_meas ξ r).aestronglyMeasurable
    ⟨1,fun v => (Real.norm_of_nonneg (probe_pos _ _ _).le).trans_le (probe_le hr ξ v)⟩

theorem radial (hγ : VerySoft γ) (hd : -2-γ < δ) (hu : δ ≤ 1)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hB : Expected volume (fun v => f v^3) B) (v : Velocity) :
    Expected volume (fun w => speed (v,w) ^ (γ+δ) * f w) (cost γ δ B) := by
  have hk : VerySoft ((γ+δ)/2-2) := ⟨by linarith,by linarith [hγ.2]⟩
  have h := singular_mean hf hm hk hB v
  have he (s : ℝ) (hs : 0 ≤ s) : (s ^ ((γ+δ)/2-2+2))^2 = s ^ (γ+δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs]
    congr 1
    push_cast
    ring
  simp_rw [he _ (speed_nonneg _)] at h
  exact h

def pairWeight (γ δ : ℝ) (f : Velocity → ℝ) (ξ : Velocity) (r : ℝ) (p : Pair) :=
  speed p ^ (γ+δ) * probe ξ r p.1 * product f f p

theorem pair_nn (hf : PositiveDensity f) (γ δ : ℝ) (ξ : Velocity) (r : ℝ) (p : Pair) :
    0 ≤ pairWeight γ δ f ξ r p :=
  mul_nonneg (mul_nonneg (rpow_nonneg (speed_nonneg p) _) (probe_pos _ _ _).le)
    (product_pos hf _).le

theorem pair_estimate (hγ : VerySoft γ) (hd : -2-γ < δ) (hu : δ ≤ 1)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hB : Expected volume (fun v => f v^3) B) (ξ : Velocity) (hr : 0 < r) :
    Expected volume (pairWeight γ δ f ξ r) (cost γ δ B * average f ξ r) := by
  have hn := (integral_nonneg fun v => pow_nonneg (hf.pos v).le 3).trans hB.le
  have he : Expected volume (fun v => probe ξ r v * f v) (average f ξ r) :=
    ⟨average_int hr hf.integrable ξ,le_rfl⟩
  have hp : Measurable (product f f) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hx : Measurable (pairWeight γ δ f ξ r) :=
    ((continuous_speed.measurable.pow_const _).mul ((probe_meas ξ r).comp measurable_fst)).mul hp
  rw [Measure.volume_eq_prod]
  refine Fisher.Temporal.joint hx (pair_nn hf _ _ _ _) (he.scale (cost_nonneg hn γ δ))
    (ae_of_all _ fun v => ?_)
  have hh := (radial hγ hd hu hf hm hB v).scale
    (mul_nonneg (probe_pos ξ r v).le (hf.pos v).le)
  rw [mul_comm (cost _ _ _)]
  convert hh using 1
  funext w
  unfold pairWeight product
  ring

end Continuation.Backward
end FengWangKac.Boltzmann
