import FengWangKac.BoltzmannHSLuModulus
import FengWangKac.SharpLowerRowApprox
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A fixed countable family of smooth velocity tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action
open TopologicalSpace

structure Probe (ψ : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  compact : HasCompactSupport ψ
  bound : ∀ v, |ψ v| ≤ 1

def probeSpace := {f : C(Velocity, ℝ) | Probe f}

instance : Nonempty probeSpace := by
  refine ⟨⟨0,contDiff_const,?_,by simp⟩⟩
  change HasCompactSupport (0 : Velocity → ℝ)
  exact HasCompactSupport.zero

def row (n : ℕ) : Velocity → ℝ := (denseSeq probeSpace n).val

theorem row_probe (n : ℕ) : Probe (row n) := (denseSeq probeSpace n).property

theorem row_uniform (h : Probe ψ) {S : Set Velocity} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ v ∈ S, |ψ v - row n v| < ε := by
  let y : probeSpace := ⟨⟨ψ,h.smooth.continuous⟩,h⟩
  have hU : {g : C(Velocity,ℝ) | ∀ v ∈ S, dist (g v) (y.val v) < ε} ∈ 𝓝 y.val := by
    exact (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity).mem_iff.mpr
      ⟨(S,ε),⟨hS,hε⟩,fun _ h => h⟩
  have hd := denseRange_denseSeq probeSpace y
  obtain ⟨_,hx,n,rfl⟩ := mem_closure_iff_nhds.mp hd _
    ((continuous_subtype_val (p := fun x => x ∈ probeSpace)).continuousAt.preimage_mem_nhds hU)
  refine ⟨n,fun v hv => ?_⟩
  rw [abs_sub_comm,← Real.dist_eq]
  exact hx v hv

def windowTest (m : ℕ) := Sharp.First.cutoff m

theorem window_mem (m : ℕ) (v : Velocity) : windowTest m v ∈ Icc (0:ℝ) 1 :=
  ⟨fluxCutoff_nonneg _ _,fluxCutoff_le_one _ _⟩

theorem window_probe (m : ℕ) : Probe (windowTest m) :=
  ⟨(Sharp.First.cutoff_smooth m).of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat)))),Sharp.First.cutoff_compact m,
    fun v => (abs_of_nonneg (window_mem m v).1).trans_le (window_mem m v).2⟩

def localized (m n : ℕ) (v : Velocity) := windowTest m v * row n v

theorem localized_probe (m n : ℕ) : Probe (localized m n) := by
  refine ⟨(window_probe m).smooth.mul (row_probe n).smooth,(window_probe m).compact.mul_right,
    fun v => ?_⟩
  rw [localized,abs_mul]
  exact mul_le_one₀ ((window_probe m).bound v) (abs_nonneg _) ((row_probe n).bound v)

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
