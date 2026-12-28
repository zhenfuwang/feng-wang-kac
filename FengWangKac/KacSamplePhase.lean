import FengWangKac.KacSampleComplex

/-! # Conditional phase dynamics with the drift and the directional quadratic rate -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def observation (φ : Configuration N → ℝ) (X : ℝ → Ω → Configuration N) (t : ℝ) (x : Ω) :=
  φ (X t x)

def action (φ : Configuration N → ℝ) (X : ℝ → Ω → Configuration N) (w : ℝ × Ω) :=
  generator φ (X w.1 w.2)

def variation (φ : Configuration N → ℝ) (X : ℝ → Ω → Configuration N) (w : ℝ × Ω) :=
  covariation φ φ (X w.1 w.2)

theorem Sample.phase_balance [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.Balance Q h.filtration (Ito.wave (observation φ X))
      (Ito.waveGenerator (observation φ X) (action φ X) (variation φ X)) := by
  have h₁ := h.complex_balance (cos_smooth hc) (cos_compact hk)
  have h₂ := h.complex_balance (sin_smooth hc) (sin_compact hk)
  have he := (Ito.Balance.constant Q h.filtration 1).add (h₁.add (h₂.mul Complex.I))
  have hw : Ito.wave (observation φ X) =
      fun t x => 1 + ((cosTest φ (X t x) : ℂ) + (sinTest φ (X t x) : ℂ) * Complex.I) :=
    funext fun _ => funext fun _ => phase_parts _ _
  rw [hw]
  refine he.congr_rate (fun _ _ => ae_of_all _ fun w => ?_)
  simp only [zero_add]
  exact symbol_eq hc (X w.1 w.2)

end FengWangKac.KacProcess
