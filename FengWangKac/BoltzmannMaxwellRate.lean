import FengWangKac.BoltzmannCutoffUnique
import FengWangKac.RelativeScoreCongr

/-! # The Maxwell bound for every solution in the cutoff class -/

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
open scoped InnerProductSpace
variable {X Y : ℝ → Configuration n → ℝ} {C' a' : ℝ}

theorem CutoffSolution.bounded_rate (hX : CutoffSolution W (u 0) C' a' X)
    (ha' : 0 < a') (hu : GaussianCurve u T c C a A) (hw : W.pair.Bounded L)
    (hq : SolvesCutoff W u T) (hn : 2 ≤ n) (hp : 0 < s) (hp' : 2*s ≤ 1)
    (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    EntropyPair (X t) (tensorDensity (u t)) ∧ normalizedEntropy (X t) (tensorDensity (u t)) ≤
      (n:ℝ)^(-kappa s) * (exp (productionConstant c C a A s * L * t) - 1) := by
  have he := (hu.initial.bounded_solution hn hw).unique hX hu.initial.decay ha' hn hw ht.1
  have hr := hu.bounded_rate hw hq hn hp hp' ha ht
  exact ⟨hr.1.congr_left he,(normalizedEntropy_congr_left he.symm _).trans_le hr.2⟩

theorem CutoffSolution.maxwell_rate (hX : CutoffSolution (full b 0) (u 0) C' a' X)
    (ha' : 0 < a') (hu : GaussianCurve u T c C a A) (hb : b.Cutoff)
    (hq : SolvesCutoff (full b 0) u T) (hn : 2 ≤ n) (hp : 0 < s) (hp' : 2*s ≤ 1)
    (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    EntropyPair (X t) (tensorDensity (u t)) ∧ normalizedEntropy (X t) (tensorDensity (u t)) ≤
      (n:ℝ)^(-kappa s) * (exp (productionConstant c C a A s * b.mass * t) - 1) :=
  hX.bounded_rate ha' hu (maxwell_frequency hb) hq hn hp hp' ha ht

end FengWangKac.Boltzmann
