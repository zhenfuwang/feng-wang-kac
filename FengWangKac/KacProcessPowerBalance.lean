import FengWangKac.KacProcessPolynomial

/-! # Polynomial tests against initial observables of the increment -/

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

theorem compact_power (hk : HasCompactSupport φ) {m : ℕ} (hm : 0 < m) :
    HasCompactSupport (fun V => φ V ^ m) :=
  hk.comp_left (g := fun y : ℝ => y ^ m) (zero_pow hm.ne')

theorem Realization.power_balance (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (m k : ℕ) (hm : 0 < m) :
    Balance Q s t (fun x => φ (X s x) ^ m * φ (X s x) ^ k)
      (fun x => φ (X t x) ^ m * φ (X s x) ^ k)
      (fun r x => generator (fun V => φ V ^ m) (X r x) * φ (X s x) ^ k) := by
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hc.continuous
  refine h.diffusion (H := fun x => φ (X s x) ^ k) (B := K ^ k) hs hst
    ((hc.continuous.measurable.comp (past_time X hs le_rfl)).pow_const _) ?_
    (hc.pow m) (compact_power hk hm)
  intro x
  simp only [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hK (X s x)) _

end FengWangKac.KacProcess
