import FengWangKac.BoltzmannHSLuReduce

/-! # From a time-integrated variance estimate to a pointwise estimate -/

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

variable {F : ℕ → ℝ → ℝ} {ρ : ℝ → ℝ}

structure Modulus (F : ℕ → ℝ → ℝ) (ρ : ℝ → ℝ) : Prop where
  continuous : Continuous ρ
  initial : ρ 0 = 0
  estimate : ∀ n, 2 ≤ n → ∀ s ≥ 0, ∀ t ≥ 0, |F n t - F n s| ≤ ρ |t-s|

theorem Modulus.radius (h : Modulus F ρ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x, |x| ≤ δ → ρ |x| < ε := by
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := 0)) ε hε
  refine ⟨r/2,half_pos hr,fun x hx => ?_⟩
  have ha := hc (x := |x|) (by rw [Real.dist_eq,sub_zero,abs_abs]; exact hx.trans_lt (half_lt_self hr))
  rw [h.initial,Real.dist_eq,sub_zero] at ha
  exact lt_of_le_of_lt (le_abs_self _) ha

theorem Modulus.continuousOn (h : Modulus F ρ) (hn : 2 ≤ n) :
    ContinuousOn (F n) (Ici 0) := by
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hd⟩ := h.radius he
  refine ⟨δ,hδ,fun s hs hst => ?_⟩
  rw [Real.dist_eq] at *
  exact (h.estimate n hn t ht s hs).trans_lt (hd _ hst.le)

theorem Modulus.integrable (h : Modulus F ρ) (hn : 2 ≤ n) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (F n) volume s t :=
  ((h.continuousOn hn).mono fun _ hr => hs.trans hr.1).intervalIntegrable_of_Icc hst

theorem Modulus.integral_bound (h : Modulus F ρ) (hn : 2 ≤ n)
    (hs : 0 ≤ s) (ht : s + δ ≤ T) (hδ : 0 < δ)
    (hd : ∀ x, |x| ≤ δ → ρ |x| < ε) (hp : ∀ t ≥ 0, 0 ≤ F n t) :
    (F n s - ε) * δ ≤ ∫ t in (0:ℝ)..T, F n t := by
  have hs' := le_add_of_nonneg_right (a := s) hδ.le
  have hi := h.integrable hn le_rfl hs
  have hj := h.integrable hn hs hs'
  have hk := h.integrable hn (hs.trans hs') ht
  have hh : (∫ _ in s..s+δ, F n s - ε) ≤ ∫ t in s..s+δ, F n t := by
    refine intervalIntegral.integral_mono_on hs' intervalIntegrable_const hj ?_
    intro t ht
    have hl : |t-s| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hv := (h.estimate n hn s hs t (hs.trans ht.1)).trans_lt (hd _ hl)
    linarith [(abs_lt.mp hv).1]
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_comm] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.trans hj) hk,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj]
  have h₁ := intervalIntegral.integral_nonneg (f := F n) (μ := volume) hs fun _ ht => hp _ ht.1
  have h₂ := intervalIntegral.integral_nonneg (f := F n) (μ := volume) ht fun _ hv =>
    hp _ ((hs.trans hs').trans hv.1)
  linarith only [h₁,h₂,hh]

theorem Modulus.vanishing (h : Modulus F ρ) (hp : ∀ n, 2 ≤ n → ∀ t ≥ 0, 0 ≤ F n t)
    (hl : ∀ m : ℕ, Tendsto (fun n => ∫ t in (0:ℝ)..(m:ℝ), F n t) atTop (𝓝 0))
    (hs : 0 ≤ s) : Tendsto (fun n => F n s) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun ε he => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact hx.trans_le (hp n hn s hs)
  obtain ⟨δ,hδ,hd⟩ := h.radius (half_pos he)
  obtain ⟨m,hm⟩ := exists_nat_ge (s+δ)
  have ht := hl m
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds
    (show 0 < ε/2*δ by positivity))] with n hn hv
  have hh := h.integral_bound hn hs hm hδ hd (hp n hn)
  have hy := (mul_lt_mul_iff_left₀ hδ).mp (hh.trans_lt hv)
  linarith

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
