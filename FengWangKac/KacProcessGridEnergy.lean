import FengWangKac.KacProcessProbe

/-! # A common energy bound on the countable union of time grids -/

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

open Grid

theorem Realization.energy_at [IsFiniteMeasure Q] (h : Realization (propagator W hn) μ Q X)
    (ht : 0 ≤ t) : ∀ᵐ x ∂Q, energy (X t x) = energy (X 0 x) := by
  have he := h.diffusion_identity.ae_momentumEnergy_at
    (fun _ hψ => KacDiffusion.generator_comp_momentumEnergy hψ) t ht
  filter_upwards [he] with x hx
  rw [energy_eq_momentumEnergy,energy_eq_momentumEnergy,hx]

def Confined (Z : ℝ → Configuration N) (m : ℕ) : Prop :=
  ∀ n k : ℕ, ‖energy (Z (point n k))‖ ≤ m

theorem Realization.confined [IsFiniteMeasure Q] (h : Realization (propagator W hn) μ Q X) :
    ∀ᵐ x ∂Q, ∃ m, Confined (fun t => X t x) m := by
  have he := ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
    h.energy_at (point_nonneg n k)
  filter_upwards [he] with x hx
  obtain ⟨m,hm⟩ := exists_nat_ge ‖energy (X 0 x)‖
  refine ⟨m,fun n k => ?_⟩
  rw [hx n k]
  exact hm

end FengWangKac.KacProcess
