import FengWangKac.KacGridContinuity
import FengWangKac.KacPathDiffusion

/-! # Localized coordinate observations on energy sublevels -/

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

def energyBump (m : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(m:ℝ)+1,(m:ℝ)+2,by positivity,by linarith⟩

/-- A scaled coordinate on the energy sublevel. The factor three suffices
for passing from scalar estimates to the configuration norm. -/
def probe (m : ℕ) (i : Fin N) (k : Fin 3) : Configuration N → ℝ :=
  ((energyBump m) ∘ energy) * (fun V => 3 * V i k)

theorem probe_smooth (m : ℕ) (i : Fin N) (k : Fin 3) : ContDiff ℝ ∞ (probe m i k) :=
  ((energyBump m).contDiff.comp contDiff_energy).mul (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (contDiff_apply ℝ Velocity i)))

theorem probe_compact (m : ℕ) (i : Fin N) (k : Fin 3) : HasCompactSupport (probe m i k) :=
  (hasCompactSupport_comp_energy (energyBump m).hasCompactSupport).mul_right

theorem probe_inside {m : ℕ} (hm : ‖energy V‖ ≤ m) (i : Fin N) (k : Fin 3) :
    probe m i k V = 3 * V i k := by
  have he : energyBump m (energy V) = 1 := by
    apply (energyBump m).one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hm.trans (le_add_of_nonneg_right zero_le_one)
  simp only [probe,Pi.mul_apply,Function.comp_apply,he,one_mul]

end FengWangKac.KacProcess
