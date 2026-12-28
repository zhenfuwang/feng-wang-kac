import FengWangKac.KacParticleRow

/-! # Nonzero off-diagonal noise entries almost everywhere -/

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

theorem component_difference (hne : i ≠ j) (k : Fin 3) :
    ∀ᵐ V : Configuration N ∂volume, (V i - V j) k ≠ 0 := by
  let A := (entry i k - entry j k).toLinearMap
  have hker : LinearMap.ker A ≠ ⊤ := by
    intro h
    have hm : Pi.single i (EuclideanSpace.single k 1) ∈ LinearMap.ker A := by
      rw [h]
      exact Submodule.mem_top
    simp [LinearMap.mem_ker,A,Pi.single_eq_of_ne hne.symm] at hm
  rw [ae_iff]
  convert Measure.addHaar_submodule volume (LinearMap.ker A) hker using 2
  ext V
  simp [LinearMap.mem_ker,A]

theorem off_diagonal_noise (hn : 0 < N) (h₀ : z 0 ≠ 0) (h₁ : z 1 ≠ 0) :
    pairNoise N z 1 0 ≠ 0 := by
  have hz : z ≠ 0 := by intro h; exact h₀ (by simp [h])
  simp only [pairNoise,sigma_apply,coulomb,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    KacDiffusion.axis,EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]
  norm_num
  exact ⟨hn.ne',hz,⟨h₁,hz⟩,h₀⟩

theorem ae_off_diagonal (hn : 0 < N) (hne : i ≠ j) :
    ∀ᵐ V : Configuration N ∂volume, pairNoise N (V i - V j) 1 0 ≠ 0 := by
  filter_upwards [component_difference hne 0,component_difference hne 1] with V h₀ h₁
  exact off_diagonal_noise hn h₀ h₁

end FengWangKac.KacProcess
