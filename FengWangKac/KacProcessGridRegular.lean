import FengWangKac.KacProcessProbeDist
import FengWangKac.KacProcessGridEnergy

/-! # Simultaneous control of all configuration increments -/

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

theorem Confined.regular {Z : ℝ → Configuration N} {m : ℕ}
    (hc : Confined Z m) (hp : ∀ i k, Regular (fun t => probe m i k (Z t))) :
    Regular Z := by
  intro M
  have he := eventually_all.mpr fun i => eventually_all.mpr fun k => hp i k M
  filter_upwards [he] with n hn
  intro j hj
  exact probe_dist (hc n (j+1)) (hc n j) (tolerance_pos _).le (fun i k => hn i k j hj)

theorem Realization.grid_regular [IsFiniteMeasure Q] (h : Realization (propagator W hn) μ Q X) :
    ∀ᵐ x ∂Q, Regular (fun t => X t x) := by
  have he := ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    Grid.regular (h.fourth_moment (probe_smooth m i k) (probe_compact m i k))
  filter_upwards [he,h.confined] with x hx hc
  obtain ⟨m,hm⟩ := hc
  exact hm.regular (hx m)

theorem probe_separates {P : Configuration N} (h : ∀ m i k, probe m i k V = probe m i k P) :
    V = P := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max ‖energy V‖ ‖energy P‖)
  obtain ⟨hv,hp⟩ := max_le_iff.mp hm
  exact dist_le_zero.mp (probe_dist hv hp le_rfl (fun i k => by rw [h,dist_self]))

end FengWangKac.KacProcess
