import FengWangKac.BoltzmannHSLuInterval

/-! # A countable, time-integrated criterion for uniform entropic chaos -/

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

theorem variance_modulus (hP : P.Limit φ u) (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hψ : Probe ψ) :
    ∃ ρ, Modulus (variance (particles hf hb hγ) u ψ) ρ := by
  obtain ⟨ρ,hc,h₀,h⟩ := uniform_modulus hP hf hb hγ hψ.smooth hψ.compact hψ.bound
  exact ⟨ρ,hc,h₀,h⟩

theorem variance_bound (hz : ProbabilityFamily (family Z s)) (hu : Density (u s))
    (hn : 0 < n) (hψ : Probe ψ) : ‖variance Z u ψ n s‖ ≤ 4 := by
  obtain ⟨hp,hm⟩ := hz n hn
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hx := square_test hψ.smooth.continuous hψ.bound (target hu hψ.bound) (n := n)
  rw [variance_eq,expectation]
  refine (norm_integral_le_of_norm_le (hi.mul_const 4) ?_).trans_eq ?_
  · filter_upwards [hp] with V hv
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ Z n s V from hv)]
    exact mul_le_mul_of_nonneg_left (hx.bound V) hv
  rw [integral_mul_const,hm,one_mul]

/-- Only countably many velocity tests and integer time horizons are used. -/
def Integrated (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ ψ ∈ fixedTests, ∀ m : ℕ,
    Tendsto (fun n => ∫ t in (0:ℝ)..(m:ℝ), variance Z u ψ n t) atTop (𝓝 0)

theorem Integrated.at_time (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (h : Integrated (particles hf hb hγ) u) (ht : 0 ≤ t) :
    EmpiricalL2 (particles hf hb hγ) u t := by
  refine countable_criterion (hP.density _ ht) (family_law hf hb hγ ht).1 fun ψ hψ => ?_
  obtain ⟨_,hm⟩ := variance_modulus hP hf hb hγ (fixed_probe hψ)
  exact hm.vanishing (fun n hn s hs =>
    variance_nonneg (family_law hf hb hγ hs).1 (by omega : 0 < n) ψ u) (h ψ hψ) ht

theorem iff_integrated (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
      Integrated (particles hf.slice hb.folded hγ) u := by
  rw [iff_empirical_l2 hP hf hb hγ]
  constructor
  · intro h ψ hψ m
    have hp := fixed_probe hψ
    obtain ⟨_,hm⟩ := variance_modulus hP hf.slice hb.folded hγ hp
    have ht : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hh := intervals (Y := variance (particles hf.slice hb.folded hγ) u ψ)
      (X := fun _ => 0) (B := 4) ht
      ((eventually_ge_atTop 2).mono fun _ hn => hm.integrable hn le_rfl ht)
      ((eventually_ge_atTop 2).mono fun n hn t h =>
        variance_bound (family_law hf.slice hb.folded hγ h.1.le).1 (hP.density _ h.1.le)
          (by omega : 0 < n) hp)
      (ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1)
        (h.mono fun _ he => he ψ hp.smooth.continuous hp.bound))
    simpa using hh.2
  intro h
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    h.at_time hP hf.slice hb.folded hγ (mem_Ioi.mp ht).le

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
