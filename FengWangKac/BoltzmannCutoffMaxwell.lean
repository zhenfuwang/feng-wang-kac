import FengWangKac.BoltzmannPortionRate
import FengWangKac.BoltzmannParticleLimit

/-! # Relative entropy for cutoff Maxwell molecules -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology

theorem GaussianDatum.bounded_solution (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) :
    CutoffSolution W f C a (fun t => hf.boundedFlow hn hw t) := by
  refine ⟨?_,fun _ ht => hf.bounded_law hn hw ht,fun _ hg t _ =>
    master_derivative hn hw (hf.initial n) hg t⟩
  simp only [boundedFlow,Form.flow_zero]
  exact hf.initial_ae n

theorem bounded_dynamics (hu : GaussianCurve u T c C a A) (hw : W.pair.Bounded L)
    (hq : SolvesCutoff W u T) (hn : 2 ≤ n) (hp : 0 < s) (hp' : 2*s ≤ 1) (ha : s < a/A) :
    ∃ X : ℝ → Configuration n → ℝ, CutoffSolution W (u 0) C a X ∧
      ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t)) ∧
        normalizedEntropy (X t) (tensorDensity (u t)) ≤
          (n:ℝ)^(-kappa s) * (exp (productionConstant c C a A s * L * t) - 1) :=
  ⟨_,hu.initial.bounded_solution hn hw,fun _ ht => hu.bounded_rate hw hq hn hp hp' ha ht⟩

theorem cutoff_maxwell (hu : GaussianCurve u T c C a A) (hb : b.Cutoff)
    (hq : SolvesCutoff (full b 0) u T) (hn : 2 ≤ n)
    (hp : 0 < s) (hp' : 2*s ≤ 1) (ha : s < a/A) :
    ∃ X : ℝ → Configuration n → ℝ, CutoffSolution (full b 0) (u 0) C a X ∧
      ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t)) ∧
        normalizedEntropy (X t) (tensorDensity (u t)) ≤
          (n:ℝ)^(-kappa s) * (exp (productionConstant c C a A s * b.mass * t) - 1) :=
  bounded_dynamics hu (maxwell_frequency hb) hq hn hp hp' ha

end FengWangKac.Boltzmann
