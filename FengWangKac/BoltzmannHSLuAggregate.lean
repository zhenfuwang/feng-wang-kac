import FengWangKac.BoltzmannHSLuWeighted

/-! # One bounded scalar limit characterizes entropic chaos on the entire half-line -/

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

theorem integrated_iff_aggregate (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    Integrated (particles hf hb hγ) u ↔
      Tendsto (aggregate (particles hf hb hγ) u) atTop (𝓝 0) := by
  let Z := particles hf hb hγ
  constructor
  · intro h
    have hh : ∀ k, Tendsto (fun n => component Z u n k) atTop (𝓝 0) := by
      intro k
      simpa only [component,mul_zero] using
        (h _ (enumerated k) (enumeration k).2).const_mul (share k)
    have hu := tendsto_tsum_of_dominated_convergence (f := component Z u) (g := fun _ => 0)
      quota_summable hh (by
        filter_upwards [eventually_ge_atTop 2] with n hn
        intro k
        obtain ⟨hp,hl⟩ := component_bound hP hf hb hγ hn k
        rw [Real.norm_of_nonneg hp]
        exact hl)
    simpa only [aggregate,tsum_zero] using hu
  intro h ψ hψ m
  have ht : (ψ,m) ∈ range enumeration := by
    rw [show range enumeration = fixedTests ×ˢ univ from
      (Classical.choose_spec enumeration_exists).symm]
    exact ⟨hψ,mem_univ _⟩
  obtain ⟨k,hk⟩ := ht
  have hh : Tendsto (fun n => component Z u n k) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact (component_bound hP hf hb hγ hn k).1
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hv := component_bound hP hf hb hγ hn
    have hs := Summable.of_nonneg_of_le (fun j => (hv j).1) (fun j => (hv j).2) quota_summable
    exact hs.le_tsum k (fun j _ => (hv j).1)
  simpa only [component,hk,mul_div_cancel_left₀ _ (share_pos k).ne',zero_div] using
    hh.div_const (share k)

theorem iff_aggregate (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
      Tendsto (aggregate (particles hf.slice hb.folded hγ) u) atTop (𝓝 0) :=
  (iff_integrated hP hf hb hγ).trans (integrated_iff_aggregate hP hf.slice hb.folded hγ)

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
