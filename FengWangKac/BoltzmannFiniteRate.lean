import FengWangKac.BoltzmannBudgetLimit
import FengWangKac.BoltzmannSoftTheorem

/-! # Uniform finite-time entropy bounds and all particle marginals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

/-- The upper bound is for entropy per particle. -/
structure FiniteRate (X : ℝ → State n) (u : ℝ → Velocity → ℝ) (T R : ℝ) : Prop where
  finite : ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t))
  pointwise : ∀ t ∈ Icc 0 T, normalizedEntropy (X t) (tensorDensity (u t)) ≤ R
  uniform : sSup ((fun t => normalizedEntropy (X t) (tensorDensity (u t))) '' Icc 0 T) ≤ R
  marginals : ∀ {j : ℕ}, 0 < j → ∀ hj : j ≤ n, ∀ t ∈ Icc 0 T,
    normalizedEntropy (marginalDensity hj (X t)) (tensorDensity (u t)) ≤ R ∧
    (∫ V, |marginalDensity hj (X t) V - tensorDensity (u t) V|) ≤ √(2*j*R)

theorem finite_rate {X : ℝ → State n} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ExchangeableDensity (X t))
    (hf : ∀ t ∈ Icc 0 T, PositiveDensity (u t))
    (hh : ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t)) ∧
      normalizedEntropy (X t) (tensorDensity (u t)) ≤ R) : FiniteRate X u T R := by
  refine ⟨fun t ht => (hh t ht).1,fun t ht => (hh t ht).2,?_,?_⟩
  · refine csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT)) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hh t ht).2
  intro j hj hjn t ht
  have he := hh t ht
  exact ⟨((hs t ht).normalized_marginal he.1 (hf t ht) hj hjn).trans he.2,
    ((hs t ht).sharp_pinsker he.1 (hf t ht) hj hjn).trans
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left he.2 (by positivity)))⟩

theorem FiniteRate.mono {X : ℝ → State n} (h : FiniteRate X u T R)
    (hd : R ≤ D) : FiniteRate X u T D := by
  refine ⟨h.finite,fun t ht => (h.pointwise t ht).trans hd,h.uniform.trans hd,?_⟩
  intro j hj hjn t ht
  have he := h.marginals hj hjn t ht
  exact ⟨he.1.trans hd,he.2.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by positivity)))⟩

theorem ProductionBudget.uniform (h : ProductionBudget b γ u T (tailLevel C a) n rate source)
    (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ) (hb : b.Folded) (hn : 2 ≤ n)
    (hs : (∫ r in (0:ℝ)..T, source r) ≤ D/(n:ℝ)) :
    FiniteRate (hu.initial.datum.solution hn hb hγ.nonpos) u T
      (((3+D)*exp (∫ r in (0:ℝ)..T, rate r) + tailError c C a A)/(n:ℝ)) := by
  apply finite_rate hu.time (fun _ ht => (hu.initial.datum.law hn hb hγ.nonpos ht.1).symmetric)
    (fun t ht => (hu.slice t ht).density)
  intro t ht
  obtain ⟨hi,he⟩ := h.entropy hu hγ hb hn ht
  have hz : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] source :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => h.nonneg _ (Ioc_subset_Icc_self hr)
  have hv : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] rate :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr =>
      zero_le_one.trans (h.margin _ (Ioc_subset_Icc_self hr))
  have hp := (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hz h.forcing).trans hs
  have hr := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hv h.coefficient
  have hq : 0 ≤ (∫ r in (0:ℝ)..t, source r) :=
    intervalIntegral.integral_nonneg ht.1 fun r hx => h.nonneg _ ⟨hx.1,hx.2.trans ht.2⟩
  refine ⟨hi,he.trans ?_⟩
  refine (add_le_add (mul_le_mul (add_le_add le_rfl hp) (exp_le_exp.mpr hr)
    (exp_pos _).le (add_nonneg (by positivity) (hq.trans hp))) le_rfl).trans_eq ?_
  ring

end FengWangKac.Boltzmann
