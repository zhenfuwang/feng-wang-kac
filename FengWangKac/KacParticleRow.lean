import FengWangKac.KacCoupledLinear
import FengWangKac.ItoOrthonormalField

/-! # Diffusion rows indexed by particle and velocity component -/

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

abbrev Component (N : ℕ) := Fin N × Fin 3

def entry (i : Fin N) (k : Fin 3) : Configuration N →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.proj i)

@[simp] theorem entry_apply (i : Fin N) (k : Fin 3) (V : Configuration N) :
    entry i k V = V i k := rfl

def noiseRow (V : Configuration N) (r : Component N) : Noise N :=
  noiseGradient (entry r.1 r.2) V

theorem row_measurable (r : Component N) :
    Measurable (fun V => noiseRow V r) :=
  noiseGradient_measurable (entry r.1 r.2).contDiff

theorem row_apply (V : Configuration N) (r : Component N) (i j : Fin N) (k : Fin 3) :
    noiseRow V r (i,j,k) = if i < j then column V i j k r.1 r.2 else 0 := by
  rw [noiseRow,noiseGradient_apply,ContinuousLinearMap.fderiv,entry_apply]

omit [MeasurableSpace Ω] in
theorem testPair_zero (X : ℝ → Ω → Configuration N) :
    testPair X (0 : Configuration N →L[ℝ] ℝ) = 0 := by
  apply Prod.ext
  · funext w
    ext ⟨i,j,k⟩
    change noiseGradient (0 : Configuration N →L[ℝ] ℝ) (X w.1 w.2) (i,j,k) = 0
    rw [noiseGradient_apply,ContinuousLinearMap.fderiv]
    simp
  funext t x
  change martingalePart (0 : Configuration N →L[ℝ] ℝ) X t x = 0
  simp only [martingalePart,Ito.compensated,observation,Ito.driftIntegral,Ito.accum,
    action,generator_functional,ContinuousLinearMap.zero_apply,integral_zero,sub_zero]

end FengWangKac.KacProcess
