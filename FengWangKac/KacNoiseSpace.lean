import FengWangKac.KacSampleCompensated

/-! # The Euclidean space of directional diffusion coefficients -/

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

/-- Only entries with i < j act on a particle. Padding by zero makes
all coefficient vectors live in one rectangular Euclidean space. -/
abbrev Channel (N : ℕ) := Fin N × Fin N × Fin 3
abbrev Noise (N : ℕ) := EuclideanSpace ℝ (Channel N)

def noiseGradient (φ : Configuration N → ℝ) (V : Configuration N) : Noise N :=
  WithLp.toLp 2 (fun p : Channel N =>
    if p.1 < p.2.1 then fderiv ℝ φ V (column V p.1 p.2.1 p.2.2) else 0)

theorem noiseGradient_apply (φ : Configuration N → ℝ) (V : Configuration N)
    (i j : Fin N) (k : Fin 3) :
    noiseGradient φ V (i,j,k) = if i < j then fderiv ℝ φ V (column V i j k) else 0 := rfl

theorem noiseGradient_measurable (hc : ContDiff ℝ ∞ φ) : Measurable (noiseGradient φ) := by
  have hm : Measurable (fun V => fun p : Channel N =>
      if p.1 < p.2.1 then fderiv ℝ φ V (column V p.1 p.2.1 p.2.2) else 0) := by
    apply measurable_pi_iff.mpr
    rintro ⟨i,j,k⟩
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact linear_measurable hc (column_measurable i j k)
    simp only [if_neg hij]
    exact measurable_const
  exact (PiLp.continuous_toLp 2 (fun _ : Channel N => ℝ)).measurable.comp hm

end FengWangKac.KacProcess
